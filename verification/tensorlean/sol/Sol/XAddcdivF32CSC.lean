import Sol.F32XTheoremCSC
import Sol.Instance

/-! The fp32 `addcdiv` elementwise kernel with mixed strides (input 1 contiguous, input 2 strided, input 3 contiguous)
is correct for every launch shape meeting `F32XLaunch`, as an instance of `Sol.F32XCSC.ternx_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.XAddcdivF32CSC
open Sol.F32XCSC
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "addcdiv_f32_csc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored in a tail window for input elements `x`, `y`, `z` (first, second, third input). -/
def bt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)

/-- The value stored in a full window for the three operands `x`, `y`, `z`. -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)

instance_of ternx_f32_every_element bt vt

end Sol.XAddcdivF32CSC
