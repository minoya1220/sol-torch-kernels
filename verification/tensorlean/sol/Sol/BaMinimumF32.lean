import Sol.F32ATheorem
import Sol.Instance

/-! The fp32 `minimum` elementwise kernel with its first input broadcast along the row is correct for every launch
shape meeting the preconditions, as an instance of `Sol.F32A.bcastA_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BaMinimumF32
open Sol.F32A
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "minimum_f32_bc01.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for the vector element `x` (second argument) and the broadcast element `y`
(first argument), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)

/-- The value stored in vector lane `j`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)

instance_of bcastA_f32_every_element ut vf

end Sol.BaMinimumF32
