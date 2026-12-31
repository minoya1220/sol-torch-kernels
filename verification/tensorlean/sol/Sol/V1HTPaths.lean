import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The vector-width-1 16-bit kernel's paths

Three paths: the thread has no row (`t ≥ T`), its element is in the row (`0 ≤ r < n`), or it is not.
Each is a run of `pathExec` with a decision table for the branch guards it meets. -/

namespace Sol.V1HT

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "clamp_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 1
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (u : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 (.selp) (.app2 (.fsetp .ge false .bf16 false) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) x y) y x)))) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel u).check bd = true

end Sol.V1HT
