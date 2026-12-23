import Sol.Cmp16MxTheorem
import Sol.Cmp16MxBody

/-!
# The twelve bf16 and fp16 comparison kernels with the first input contiguous and the second strided (eq, ne, lt, le, gt, ge; bool output)

Each kernel's paths match the template's records with its own comparison (checked by `decide` in the
Lean kernel), and each comparison reads no valuation, so `cmp_b16_symbolic` and
`cmp_b16_every_element` apply. The comparisons are the kernels' own `setp` instructions on bf16 or fp16
(`setp.eq`, `setp.neu`, `setp.lt`, `setp.le`, `setp.gt`, `setp.ge`).
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.Cmp16Mx

def cEq : Fn2 := .fsetp .eq false .bf16 false
def cNe : Fn2 := .fsetp .ne true .bf16 false
def cLt : Fn2 := .fsetp .lt false .bf16 false
def cLe : Fn2 := .fsetp .le false .bf16 false
def cGt : Fn2 := .fsetp .gt false .bf16 false
def cGe : Fn2 := .fsetp .ge false .bf16 false
def cEqF16 : Fn2 := .fsetp .eq false .f16 false
def cNeF16 : Fn2 := .fsetp .ne true .f16 false
def cLtF16 : Fn2 := .fsetp .lt false .f16 false
def cLeF16 : Fn2 := .fsetp .le false .f16 false
def cGtF16 : Fn2 := .fsetp .gt false .f16 false
def cGeF16 : Fn2 := .fsetp .ge false .f16 false

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "paths_ok" : term => `(⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩)

theorem eq_paths : PathsOk Sol.Cmp16MxBody.eq cEq := paths_ok
theorem ne_paths : PathsOk Sol.Cmp16MxBody.ne cNe := paths_ok
theorem lt_paths : PathsOk Sol.Cmp16MxBody.lt cLt := paths_ok
theorem le_paths : PathsOk Sol.Cmp16MxBody.le cLe := paths_ok
theorem gt_paths : PathsOk Sol.Cmp16MxBody.gt cGt := paths_ok
theorem ge_paths : PathsOk Sol.Cmp16MxBody.ge cGe := paths_ok
theorem eqF16_paths : PathsOk Sol.Cmp16MxBody.eqF16 cEqF16 := paths_ok
theorem neF16_paths : PathsOk Sol.Cmp16MxBody.neF16 cNeF16 := paths_ok
theorem ltF16_paths : PathsOk Sol.Cmp16MxBody.ltF16 cLtF16 := paths_ok
theorem leF16_paths : PathsOk Sol.Cmp16MxBody.leF16 cLeF16 := paths_ok
theorem gtF16_paths : PathsOk Sol.Cmp16MxBody.gtF16 cGtF16 := paths_ok
theorem geF16_paths : PathsOk Sol.Cmp16MxBody.geF16 cGeF16 := paths_ok

theorem envFree : Sol.WarpEnv.fn2EnvFree cEq = true ∧
    Sol.WarpEnv.fn2EnvFree cNe = true ∧
    Sol.WarpEnv.fn2EnvFree cLt = true ∧
    Sol.WarpEnv.fn2EnvFree cLe = true ∧
    Sol.WarpEnv.fn2EnvFree cGt = true ∧
    Sol.WarpEnv.fn2EnvFree cGe = true ∧
    Sol.WarpEnv.fn2EnvFree cEqF16 = true ∧
    Sol.WarpEnv.fn2EnvFree cNeF16 = true ∧
    Sol.WarpEnv.fn2EnvFree cLtF16 = true ∧
    Sol.WarpEnv.fn2EnvFree cLeF16 = true ∧
    Sol.WarpEnv.fn2EnvFree cGtF16 = true ∧
    Sol.WarpEnv.fn2EnvFree cGeF16 = true := by decide

end Sol.Cmp16Mx
