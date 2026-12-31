import Sol.F32Theorem
import Sol.Instance

/-! The fp32 `minimum` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32.binop_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.EwMinimumF32
open Sol.F32

def body : Stmt := stmt_of% (include_str "minimum_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)

instance_of binop_f32_every_element ut

end Sol.EwMinimumF32
