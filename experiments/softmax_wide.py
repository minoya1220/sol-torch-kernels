"""Why softmax forward falls to 0.78x torch at 1024 x 131072 bf16. The guess: each row is one
block of 256 threads that caches 8 windows per thread (16384 of the row's elements) and reads
the rest again in its second pass. With 2 blocks per SM (94 registers) the card has 72 rows in
flight, 18 MiB of input plus the output going through L2, which may push the re-read out of L2
to DRAM. At 65536 columns the same is 9 MiB, and softmax runs at 0.97x.

Variants change the rows in flight and the share of each row kept in registers:
- builder: as on reduction-window (cache 8, 94 regs, 2 blocks per SM, 72 rows in flight).
- 1 block/SM: dynamic shared memory padding so that one block fits per SM (36 rows).
- cache 4: 66 regs, 3 blocks per SM (108 rows), 8192 elements per row cached.
- cache 16: 166 regs, 1 block per SM (36 rows), 32768 elements cached.
- chunks of 36: the builder's kernel launched on 36 rows at a time, one after another.
Each is checked against torch, then all are timed interleaved over 5 rounds. "extra MiB" is
the time at the 1:1 reference's GB/s minus the 512 MiB the op must move, a rough measure of
what was read twice from DRAM.
Run from the repo root: python experiments/softmax_wide.py"""

import statistics

import torch

import sol_kernels.reduction as red
from sol_eval.cases import Case
from sol_eval.measure import measure
from sol_eval.ops import OPS
from sol_eval.stream import stream_bandwidth

op = OPS["softmax_fwd"]
ROUNDS = 5
VARIANTS = {"builder": (0, 8), "1 block/SM": (60000, 8), "cache 4": (0, 4), "cache 16": (0, 16)}
CHUNK = 36


def chunked(x, chunk):
    fns = [(op.build(x[i:i + chunk]), i) for i in range(0, x.shape[0], chunk)]

    def fn(x, *, out):
        for f, i in fns:
            f(x[i:i + chunk], out=out[i:i + chunk])
        return out
    return fn


ref = stream_bandwidth(1, 1)
print(f"{torch.cuda.get_device_name()}, 1:1 reference {ref:.1f} GB/s")
for cols in (65536, 131072):
    case = Case(2**27 // cols, cols, torch.bfloat16)
    (x,) = op.make_inputs(case, torch.Generator("cuda").manual_seed(case.seed))
    expect = torch.softmax(x, -1)
    fns = {}
    for name, (pad, cache) in VARIANTS.items():
        red.SMEM_PAD, red.MAX_CACHE = pad, cache
        fns[name] = op.build(x)
    red.SMEM_PAD, red.MAX_CACHE = 0, 8
    fns[f"chunks of {CHUNK}"] = chunked(x, CHUNK)
    fns["torch"] = lambda x, *, out: out.copy_(torch.softmax(x, -1))  # timed below without the copy
    print(f"\n{x.shape[0]} x {cols}")
    for name, fn in fns.items():
        if name == "torch":
            continue
        out = torch.empty_like(x)
        fn(x, out=out)
        print(f"{name:>14}: max |out - torch| {(out.float() - expect.float()).abs().max().item():.3g}")
    times = {name: [] for name in fns}
    for _ in range(ROUNDS):
        for name, fn in fns.items():
            if name == "torch":
                times[name].append(measure(lambda x, *, out: torch.softmax(x, -1), (x,), torch.empty_like(x)))
            else:
                times[name].append(measure(fn, (x,), torch.empty_like(x)))
    nbytes = 2 * x.nbytes
    t_torch = statistics.median(times["torch"])
    print(f"{'variant':>14} {'median us':>10} {'GB/s':>7} {'of ref':>7} {'vs torch':>9} {'extra MiB':>10}")
    for name, ts in times.items():
        m = statistics.median(ts)
        extra = (m * ref * 1e3 - nbytes) / 2**20
        print(f"{name:>14} {m:>10.1f} {nbytes / m / 1e3:>7.1f} {nbytes / m / 1e3 / ref:>7.3f} {t_torch / m:>9.3f} {extra:>10.0f}")
