import Sol.F32UTheorem
import Sol.Instance

/-! The fp32 `leaky_relu` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32U.unop_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnLeakyReluF32
open Sol.F32U

def body : Stmt := stmt_of% (include_str "leaky_relu_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))

instance_of unop_f32_every_element ut

end Sol.UnLeakyReluF32
