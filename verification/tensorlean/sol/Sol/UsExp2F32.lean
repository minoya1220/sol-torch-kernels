import Sol.F32STheorem
import Sol.Instance

/-! The fp32 `exp2` elementwise kernel compiled for an input with any row stride is correct for every launch shape
meeting `F32SLaunch`, as an instance of `Sol.F32S.unops_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsExp2F32
open Sol.F32S
open Sol.F32U (UCongr)

def body : Stmt := stmt_of% (include_str "exp2_f32_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x

instance_of unops_f32_every_element ut

end Sol.UsExp2F32
