"""Does one load in flight per thread hold back cross-entropy forward? Times PR 20's CE forward
as built today, variants with more loads in flight per thread (unroll) and with more warps per SM
(a register cap through min blocks per SM), and torch.compile, interleaved, at 4194 x 32000 bf16.
Each variant folds the windows in the same order as the builder, so its outputs must equal the
builder's bit for bit. Run from the repo root: python experiments/ce_loads.py."""

import statistics

import torch

import sol_kernels.reduction as red
from sol_eval.fused import CE_FWD, ce_case
from sol_eval.measure import measure

# name: (loads in flight per thread, min blocks per SM). Registers and spills from ptxas (sm_120a):
VARIANTS = {
    "builder (u1)": (1, 0),       # 117 regs, 2 blocks/SM, 8 KB of logits in flight per SM
    "u2 alone": (2, 0),           # 155 regs, 1 block/SM, 8 KB: unrolled, same bytes in flight
    "u1 min3": (1, 3),            # 80 regs (56 B spill), 3 blocks/SM, 12 KB
    "u2 min2": (2, 2),            # 128 regs (12 B spill), 2 blocks/SM, 16 KB
    "u4 min2": (4, 2),            # 128 regs (180 B spill), 2 blocks/SM, 32 KB
}
ROUNDS = 5

op = CE_FWD
case = ce_case(2**27 // 32000, 32000, torch.bfloat16)
gen = torch.Generator("cuda").manual_seed(case.seed)
inputs = op.make_inputs(case, gen)
options = op.options(case)
x = inputs[0]
print(f"{torch.cuda.get_device_name()}, case {case}, logits {x.nbytes / 2**20:.0f} MiB")

fns = {}
for name, (u, b) in VARIANTS.items():
    red.UNROLL, red.MIN_BLOCKS = u, b
    fn = op.build(*inputs, **options)
    out = op.make_out(*inputs, **options)
    fn(*inputs, out=out)
    fns[name] = (fn, out)
red.UNROLL, red.MIN_BLOCKS = 1, 0

base = fns["builder (u1)"][1]
for name, (_, out) in fns.items():
    same = all(torch.equal(a, b) for a, b in zip(out, base))
    print(f"{name:>14}: outputs equal the builder's: {same}")

torch_out = op.make_out(*inputs, **options)
op.torch_fn(*inputs, out=torch_out, **options)
print(f"loss: builder {base[0].item():.6f}, torch {torch_out[0].item():.6f}")

compiled = torch.compile(lambda *xs: op.torch_call(*xs, **options), dynamic=False, fullgraph=True)
compiled(*inputs)

times = {name: [] for name in [*VARIANTS, "torch.compile", "torch"]}
for _ in range(ROUNDS):
    for name, (fn, out) in fns.items():
        times[name].append(measure(fn, inputs, out))
    times["torch.compile"].append(measure(lambda *xs, out: compiled(*xs), inputs, torch_out))
    times["torch"].append(measure(lambda *xs, out: op.torch_fn(*xs, out=out, **options), inputs, torch_out))

nbytes = op.nbytes(*inputs, **options)
ref = statistics.median(times["torch.compile"])
print(f"\n{'kernel':>14} {'median us':>10} {'min':>8} {'max':>8} {'GB/s':>7} {'compile/this':>13}")
for name, ts in times.items():
    m = statistics.median(ts)
    print(f"{name:>14} {m:>10.1f} {min(ts):>8.1f} {max(ts):>8.1f} {nbytes / m / 1e3:>7.0f} {ref / m:>13.3f}")
