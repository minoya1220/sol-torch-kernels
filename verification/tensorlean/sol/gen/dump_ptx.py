"""Dump sm_120a PTX for bf16 (or, with EW_DTYPE=f16 or f32, fp16 or fp32) elementwise ops: run from an
empty directory per op with CUTE_DSL_ARCH=sm_120a CUTE_DSL_KEEP=ptx; the PTX lands in the current
directory. bf16 and fp16 use vector width 8, fp32 vector width 4 (16 bytes in each case)."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "src"))
import torch
from sol_kernels.elementwise import compile_kernel
from sol_kernels.elementwise_ops import ELEMENTWISE_OPS
dtype = {"bf16": torch.bfloat16, "f16": torch.float16, "f32": torch.float32}[os.environ.get("EW_DTYPE", "bf16")]
vec = 4 if dtype == torch.float32 else 8
names = sys.argv[1:]
ops = {o.name: o for o in ELEMENTWISE_OPS}
for nm in names:
    o = ops[nm]
    dt = (dtype,) * (o.arity + 1)
    compile_kernel(o.f, dt, dtype, (1,) * o.arity, 1, vec)
    print(nm, "ok")
