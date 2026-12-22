import Sol.CmpNxTheorem
import Sol.CmpNxBody

/-!
# The six fp32 comparison kernels with the first input strided and the second contiguous (eq, ne, lt, le, gt, ge; bool output)

Each kernel's paths match the template's records with its own comparison (checked by `decide` in the
Lean kernel), and each comparison reads no valuation, so `cmp_f32_symbolic` and
`cmp_f32_every_element` apply. The comparisons are the kernels' own `setp` instructions:
`setp.eq.f32`, `setp.neu.f32` (true when the inputs differ or either is NaN), `setp.lt.f32`,
`setp.le.f32`, `setp.gt.f32`, `setp.ge.f32`.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.CmpNx

def cEq : Fn2 := .fsetp .eq false .f32 false
def cNe : Fn2 := .fsetp .ne true .f32 false
def cLt : Fn2 := .fsetp .lt false .f32 false
def cLe : Fn2 := .fsetp .le false .f32 false
def cGt : Fn2 := .fsetp .gt false .f32 false
def cGe : Fn2 := .fsetp .ge false .f32 false

set_option maxRecDepth 100000

macro "paths_ok" : term => `(⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel⟩)

theorem eq_paths : PathsOk Sol.CmpNxBody.eq cEq := paths_ok
theorem ne_paths : PathsOk Sol.CmpNxBody.ne cNe := paths_ok
theorem lt_paths : PathsOk Sol.CmpNxBody.lt cLt := paths_ok
theorem le_paths : PathsOk Sol.CmpNxBody.le cLe := paths_ok
theorem gt_paths : PathsOk Sol.CmpNxBody.gt cGt := paths_ok
theorem ge_paths : PathsOk Sol.CmpNxBody.ge cGe := paths_ok

theorem envFree : Sol.WarpEnv.fn2EnvFree cEq = true ∧ Sol.WarpEnv.fn2EnvFree cNe = true ∧
    Sol.WarpEnv.fn2EnvFree cLt = true ∧ Sol.WarpEnv.fn2EnvFree cLe = true ∧
    Sol.WarpEnv.fn2EnvFree cGt = true ∧ Sol.WarpEnv.fn2EnvFree cGe = true := by decide

end Sol.CmpNx
