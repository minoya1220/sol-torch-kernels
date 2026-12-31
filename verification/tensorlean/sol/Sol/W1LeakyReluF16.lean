import Sol.V1HUTheorem
import Sol.Instance

/-! The f16 `leaky_relu` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1HU.v1u_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1LeakyReluF16
open Sol.V1HU
open Sol.UnSym (UCongr)

def body : Stmt := stmt_of% (include_str "leaky_relu_f16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for input element `x`, 16-bit cell. -/
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (CTy.flt .f16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) x) (.const 1008981770)))

instance_of v1u_b16_every_element u

end Sol.W1LeakyReluF16
