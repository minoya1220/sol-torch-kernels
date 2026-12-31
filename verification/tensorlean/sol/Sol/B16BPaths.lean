import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit kernel's paths, second input broadcast along the row

As for the two-input kernel (`AddSymPaths.lean`): each path is a run of `pathExec` with a decision
table for the branch guards it meets. -/

namespace Sol.B16B

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "add_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.fbin .add {} .bf16) x y)
    (vf : Nat → SymTerm → SymTerm → SymTerm := fun
    | 0 => fun x y => (.app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x)))
    | 1 => fun x y => (.app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x)))
    | 2 => fun x y => (.app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x)))
    | _ => fun x y => (.app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))))
    full vf tail ut from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) (vf : Nat → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vf).check bd = true

end Sol.B16B
