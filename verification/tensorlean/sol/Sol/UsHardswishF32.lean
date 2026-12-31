import Sol.F32STheorem
import Sol.Instance

/-! The fp32 `hardswish` elementwise kernel compiled for an input with any row stride is correct for every launch
shape meeting `F32SLaunch`, as an instance of `Sol.F32S.unops_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsHardswishF32
open Sol.F32S
open Sol.F32U (UCongr)

def body : Stmt := stmt_of% (include_str "hardswish_f32_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (32-bit). -/
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))))) (.const 1042983595)

instance_of unops_f32_every_element ut

end Sol.UsHardswishF32
