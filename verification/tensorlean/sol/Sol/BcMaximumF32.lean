import Sol.F32BTheorem
import Sol.Instance

/-! The fp32 `maximum` elementwise kernel with its second input broadcast along the row is correct for every launch
shape meeting the preconditions, as an instance of `Sol.F32B.bcast_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BcMaximumF32
open Sol.F32B
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "maximum_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

/-- The value stored in vector lane `j`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

instance_of bcast_f32_every_element ut vf

end Sol.BcMaximumF32
