import Sol.V1Theorem
import Sol.Instance

/-! The fp32 `div` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1.v1_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1DivF32
open Sol.V1
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "div_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y

instance_of v1_f32_every_element u

end Sol.W1DivF32
