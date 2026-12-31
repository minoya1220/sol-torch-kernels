import Sol.Record
import Sol.NodeEval2
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 two-input kernel's paths, two outer dimensions

As for the one-outer-dimension kernel (`F32Paths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. Both the window count (offset 28) and the first outer
size (offset 36) are divisors, rewritten by `nzRewrite2`. -/

namespace Sol.F32O
open IntEval

/-- The launch parameters, by offset. -/
def params (a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, S0), (40, .w32, S1), (44, .w32, sa0), (48, .w32, sa1), (52, .w32, sb0), (56, .w32, sb1),
   (60, .w32, so), (64, .w32, so1)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "add_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32Int32Int32_Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 4
  offS := 36
  names := [("nO", offT (q'T 28) 36 (.var (.param 60 .w32)) (.var (.param 64 .w32))),
    ("nA", offT (q'T 28) 36 (.var (.param 44 .w32)) (.var (.param 48 .w32))),
    ("nB", offT (q'T 28) 36 (.var (.param 52 .w32)) (.var (.param 56 .w32)))]

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.fbin .add {} .f32) x y) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32O
