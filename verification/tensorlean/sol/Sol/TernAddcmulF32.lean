import Sol.F32TTheorem
import Sol.Instance

/-! The fp32 `addcmul` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32T.ternop_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.TernAddcmulF32
open Sol.F32T

def body : Stmt := stmt_of% (include_str "addcmul_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 32-bit. -/
def ut (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x

instance_of ternop_f32_every_element ut

end Sol.TernAddcmulF32
