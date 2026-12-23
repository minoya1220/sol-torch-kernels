"""Dump sm_120a PTX for bf16 (or, with EW_DTYPE=f16 or f32, fp16 or fp32) elementwise ops: run from an
empty directory per op with CUTE_DSL_ARCH=sm_120a CUTE_DSL_KEEP=ptx; the PTX lands in the current
directory. bf16 and fp16 use vector width 8, fp32 vector width 4 (16 bytes in each case). EW_STEPS sets
each input's row step (default all 1; for example EW_STEPS=1,0 broadcasts the second input along the
row, and EW_STEPS=1,s,s makes the second and third inputs strided, step unknown at compile time). EW_VEC
sets the vector width (EW_VEC=1 for the kernel the builder launches on one-element rows). An op's
bool inputs (`bool_inputs`, where's condition) are torch.bool, as the harness launches them."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "src"))
import torch
from sol_kernels.elementwise import compile_kernel
from sol_kernels.elementwise_ops import ELEMENTWISE_OPS
dtype = {"bf16": torch.bfloat16, "f16": torch.float16, "f32": torch.float32}[os.environ.get("EW_DTYPE", "bf16")]
vec = int(os.environ["EW_VEC"]) if "EW_VEC" in os.environ else (4 if dtype == torch.float32 else 8)
names = sys.argv[1:]
ops = {o.name: o for o in ELEMENTWISE_OPS}
for nm in names:
    o = ops[nm]
    dt = tuple(torch.bool if k in o.bool_inputs else dtype for k in range(o.arity)) + (dtype,)
    steps = tuple(None if x == "s" else int(x) for x in os.environ["EW_STEPS"].split(",")) if "EW_STEPS" in os.environ else (1,) * o.arity
    compile_kernel(o.f, dt, dtype, steps, 1, vec)
    print(nm, "ok")
