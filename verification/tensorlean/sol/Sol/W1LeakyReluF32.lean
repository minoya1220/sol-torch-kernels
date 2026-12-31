import Sol.V1UTheorem
import Sol.Instance

/-! The fp32 `leaky_relu` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting
the preconditions, as an instance of `Sol.V1U.v1u_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1LeakyReluF32
open Sol.V1U
open Sol.F32U (UCongr)

def body : Stmt := stmt_of% (include_str "leaky_relu_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for input element `x`, 32-bit. -/
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))

instance_of v1u_f32_every_element u

end Sol.W1LeakyReluF32
