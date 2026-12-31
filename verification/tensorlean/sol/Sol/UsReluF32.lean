import Sol.F32STheorem
import Sol.Instance

/-! The fp32 `relu` elementwise kernel compiled for an input with any row stride is correct for every launch shape
meeting `F32SLaunch`, as an instance of `Sol.F32S.unops_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsReluF32
open Sol.F32S
open Sol.F32U (UCongr)

def body : Stmt := stmt_of% (include_str "relu_f32_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f32 false) x (.const 0)) (.const 0) x

instance_of unops_f32_every_element ut

end Sol.UsReluF32
