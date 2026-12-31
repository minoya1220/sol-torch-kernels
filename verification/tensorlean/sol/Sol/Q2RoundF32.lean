import Sol.F32QTheorem
import Sol.Instance

/-! The fp32 `round` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32Q.unop_o2_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.Q2RoundF32
open Sol.F32Q
open Sol.F32U (UCongr vecSpec tailSpec)
open Sol.F32O (off)

def body : Stmt := stmt_of% (include_str "round_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (CTy.flt .f32) (CTy.flt .f32) .w32 .w32) x

instance_of unop_o2_every_element ut

end Sol.Q2RoundF32
