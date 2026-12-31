import Sol.F32OTheorem
import Sol.Instance

/-! The fp32 `maximum` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32O.binop_o2_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.O2MaximumF32
open Sol.F32O
open Sol.F32 (BCongr vecSpec tailSpec env0)

def body : Stmt := stmt_of% (include_str "maximum_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

instance_of binop_o2_every_element ut

end Sol.O2MaximumF32
