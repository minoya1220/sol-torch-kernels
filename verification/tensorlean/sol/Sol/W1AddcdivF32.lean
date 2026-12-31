import Sol.V1TTheorem
import Sol.Instance

/-! The fp32 `addcdiv` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1T.v1t_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1AddcdivF32
open Sol.V1T
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "addcdiv_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 32-bit. -/
def u (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)

instance_of v1t_f32_every_element u

end Sol.W1AddcdivF32
