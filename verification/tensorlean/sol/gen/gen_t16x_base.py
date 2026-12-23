"""Shared pieces of the generator for bf16 and fp16 three-input kernels (vector width 8) with some inputs
contiguous along the row (`c`) and the others strided (`s`): the per-mix layout. The parameter layout is
the fp32 kernels' (`gen_f32x_base.py`); only the namespace differs."""
from gen_f32x_base import SOL, ROOT, NAMES, clean, read_emit, Mix as _Mix

class Mix(_Mix):
    def __init__(self, m):
        super().__init__(m)
        self.ns = f"Sol.T16X{self.M}"
