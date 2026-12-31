import Sol.F32UTheorem
import Sol.Instance

/-! The fp32 `round` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.F32U.unop_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnRoundF32
open Sol.F32U

def body : Stmt := stmt_of% (include_str "round_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (CTy.flt .f32) (CTy.flt .f32) .w32 .w32) x

instance_of unop_f32_every_element ut

end Sol.UnRoundF32
