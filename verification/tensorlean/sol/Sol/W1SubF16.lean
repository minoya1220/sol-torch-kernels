import Sol.V1HTheorem
import Sol.Instance

/-! The f16 `sub` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1H.v1_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1SubF16
open Sol.V1H
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "sub_f16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y

instance_of v1_b16_every_element u

end Sol.W1SubF16
