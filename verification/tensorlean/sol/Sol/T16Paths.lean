import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The bf16 and fp16 three-input kernels' paths, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.T16

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "clamp_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 (.selp) (.app2 (.fsetp .ge false .bf16 false) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) x y) y x))))
    (vt : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app2 (.packD .b32) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) z) (.app1 (.lo .b32) z)) (.app1 (.lo .b32) z) (.app3 (.selp) (.app2 (.fsetp .ge false .bf16 false) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) y) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app1 (.lo .b32) x))) (.app1 (.lo .b32) z)) (.app1 (.lo .b32) z) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) y) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app1 (.lo .b32) x))))) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) z) (.app1 (.hi .b32) z)) (.app1 (.hi .b32) z) (.app3 (.selp) (.app2 (.fsetp .ge false .bf16 false) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) y) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app1 (.hi .b32) x))) (.app1 (.hi .b32) z)) (.app1 (.hi .b32) z) (.app3 (.selp) (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) y) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app3 (.selp) (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app1 (.hi .b32) x))))))
    full vt tail ut from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vt).check bd = true

end Sol.T16
