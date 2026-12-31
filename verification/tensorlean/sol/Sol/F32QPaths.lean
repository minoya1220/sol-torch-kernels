import Sol.Record
import Sol.NodeEval2
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 one-input kernel's paths, two outer dimensions

As for the two-input kernel (`F32OPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. Both the window count (offset 20) and the first outer size (offset 28)
are divisors, rewritten by `nzRewrite2`. -/

namespace Sol.F32Q
open IntEval

/-- The launch parameters, by offset. -/
def params (a o n W T S0 S1 sa0 sa1 so so1 : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, S0),
   (32, .w32, S1), (36, .w32, sa0), (40, .w32, sa1), (44, .w32, so), (48, .w32, so1)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "neg_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 4
  offS := 28
  names := [("nO", offT (q'T 20) 28 (.var (.param 44 .w32)) (.var (.param 48 .w32))),
    ("nA", offT (q'T 20) 28 (.var (.param 36 .w32)) (.var (.param 40 .w32)))]

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm := fun x => .app1 (.fun1 .neg {} .f32) x) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32Q
