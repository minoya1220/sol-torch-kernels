"""Softmax forward with each wide row split across a cluster of blocks. Today one block of 256
threads takes a row and keeps 8 windows per thread (16384 elements) in registers between its
two passes, so at 131072 columns 87.5% of the row is read twice, and the second read partly
misses L2 (softmax_wide.py: 105 to 211 MiB read beyond the 512 the op must move). With the row
split across a cluster of k blocks, each block caches its k-th: at k = 8 (131072 columns) or
k = 4 (65536) the whole row stays in registers, so it is read from DRAM once, while each SM
keeps today's 2 blocks and so its memory parallelism. The blocks merge their states through
distributed shared memory.
Each variant is checked with the harness's own rule on 64 rows of the same width (the check
works in float64 and needs several GiB at full size), and against torch on the full input by
the largest difference; then all are timed interleaved over 5 rounds against torch on
2**27 elements, as in softmax_wide.py.
With an op name (softmax_bwd), the same for that op: its output is compared with the one-block
kernel's rather than with torch.softmax.
Run from the repo root: python experiments/softmax_split.py [op]"""

import statistics
import sys

import torch

import sol_kernels.reduction as red
from sol_eval.cases import Case
from sol_eval.check import check
from sol_eval.measure import measure
from sol_eval.ops import OPS
from sol_eval.stream import stream_bandwidth

op = OPS[sys.argv[1] if len(sys.argv) > 1 else "softmax_fwd"]
ROUNDS = 5
CLUSTERS = {16384: (1, 2), 32768: (1, 2, 4), 65536: (1, 2, 4), 131072: (1, 2, 4, 8)} if op.name == "softmax_fwd" else \
    {32768: (1, 2), 65536: (1, 2, 4), 131072: (1, 2, 4)}

ref = stream_bandwidth(1, 1) if op.name == "softmax_fwd" else stream_bandwidth(2, 1)
print(f"{torch.cuda.get_device_name()}, {op.name}, reference {ref:.1f} GB/s")
for cols, clusters in CLUSTERS.items():
    case = Case(2**27 // cols, cols, torch.bfloat16)
    inputs = op.make_inputs(case, torch.Generator("cuda").manual_seed(case.seed))
    small = Case(64, cols, torch.bfloat16)
    small_inputs = op.make_inputs(small, torch.Generator("cuda").manual_seed(small.seed))
    expect = torch.softmax(inputs[0], -1) if op.name == "softmax_fwd" else None
    print(f"\n{2**27 // cols} x {cols}")
    fns = {}
    for k in clusters:
        red.CLUSTER = k
        fns[f"cluster {k}"] = op.build(*inputs)
        failure = check(op, op.build(*small_inputs), small_inputs, {})
        out = torch.empty_like(inputs[0])
        fns[f"cluster {k}"](*inputs, out=out)
        if expect is None:
            expect = out.clone()  # the one-block kernel's output, k = 1 coming first
        diff = (out.float() - expect.float()).abs().max().item()
        print(f"{f'cluster {k}':>12}: harness check on 64 rows {failure or 'pass'}, max |out - expected| {diff:.3g}")
        del out
    red.CLUSTER = 1
    del expect
    times = {name: [] for name in [*fns, "torch"]}
    for _ in range(ROUNDS):
        for name, fn in fns.items():
            times[name].append(measure(fn, inputs, torch.empty_like(inputs[0])))
        times["torch"].append(measure(lambda *xs, out: op.torch_call(*xs), inputs, torch.empty_like(inputs[0])))
    nbytes = op.nbytes(*inputs)
    t_torch = statistics.median(times["torch"])
    print(f"{'variant':>12} {'median us':>10} {'GB/s':>7} {'of ref':>7} {'vs torch':>9} {'extra MiB':>10}")
    for name, ts in times.items():
        m = statistics.median(ts)
        print(f"{name:>12} {m:>10.1f} {nbytes / m / 1e3:>7.1f} {nbytes / m / 1e3 / ref:>7.3f} {t_torch / m:>9.3f} "
              f"{(m * ref * 1e3 - nbytes) / 2**20:>10.0f}")
    del inputs, fns
    torch.cuda.empty_cache()
