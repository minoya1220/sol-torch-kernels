import Sol.F32XTheoremSSC
import Sol.Instance

/-! The fp32 `addcmul` elementwise kernel with mixed strides (input 1 strided, input 2 strided, input 3 contiguous) is
correct for every launch shape meeting `F32XLaunch`, as an instance of `Sol.F32XSSC.ternx_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.XAddcmulF32SSC
open Sol.F32XSSC
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "addcmul_f32_ssc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored in a tail window for input elements `x`, `y`, `z` (first, second, third input). -/
def bt (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x

/-- The value stored in a full window for the three operands `x`, `y`, `z`. -/
def vt (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x

instance_of ternx_f32_every_element bt vt

end Sol.XAddcmulF32SSC
