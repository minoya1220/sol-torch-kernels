"""kda_fwd's two paths against fla at the second review's shapes: the median time over 20 runs
of the one-CTA-per-head kernel, the split path and fla's chunk_kda, the split path's two
kernels alone, and the split path's worst error against the fused kernel's output. A probe for the split path, not a test.

    uv run python tools/kda_split_bench.py
"""
import cuda.bindings.driver as cuda
import torch

from sol_eval import kda
from sol_kernels.kda_fwd import kda_fwd_builder

# (batch, heads, T, d): 4 to 128 (batch, head) pairs at d = 128, 8 to 64 at d = 64, to set
# the number of pairs below which kda_fwd takes the split path
SHAPES = [(1, 4, 8192, 128), (1, 8, 8192, 128), (1, 16, 8192, 128), (2, 16, 4096, 128),
          (4, 16, 4096, 128), (2, 32, 8192, 128), (8, 16, 4096, 128),
          (1, 8, 8192, 64), (1, 16, 8192, 64), (2, 16, 4096, 64), (4, 16, 4096, 64), (8, 16, 4096, 64)]


def median_us(fn, runs=20):
    for _ in range(3):
        fn()
    times = []
    for _ in range(runs):
        a, b = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
        a.record()
        fn()
        b.record()
        torch.cuda.synchronize()
        times.append(a.elapsed_time(b) * 1000)
    return sorted(times)[runs // 2]


print("shape                fused us   split us   fla us   split vs fla   prep us  state us   max |split - fused| o, S")
for B, H, T, d in SHAPES:
    x = [t.cuda() for t in kda.make_inputs(kda.KDACase(B, H, T, d, True), torch.Generator().manual_seed(0))]
    outs = {}
    times = {}
    for name, split in (("fused", False), ("split", True)):
        fn = kda_fwd_builder(*x, split=split)
        out = kda.make_out(*x)
        times[name] = median_us(lambda: fn(*x, out=out))
        outs[name] = out
        if split:
            run_prep, run_state = fn.parts
            stream = cuda.CUstream(torch.cuda.current_stream().cuda_stream)
            times["prep"] = median_us(lambda: run_prep(*x[:5], stream))
            times["state"] = median_us(lambda: run_state(x[5], *out, stream))
    times["fla"] = median_us(lambda: kda.fla_call(*x))
    diff = [(a.float() - b.float()).abs().max().item() for a, b in zip(outs["split"], outs["fused"])]
    print(f"{B}x{H}x{T}-d{d:<4}  {times['fused']:9.0f}  {times['split']:9.0f}  {times['fla']:7.0f}"
          f"   {times['fla'] / times['split']:12.2f}  {times['prep']:7.0f}  {times['state']:8.0f}"
          f"   {diff[0]:.3g}, {diff[1]:.3g}")
