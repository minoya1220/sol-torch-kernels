import Sol.F32S3LTheorem
import Sol.Instance

/-! The fp32 `lerp` elementwise kernel compiled for three inputs that all have any row stride is correct for every
launch shape meeting `F32S3Launch`, as an instance of `Sol.F32S3L.ternss_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.S3LLerpF32
open Sol.F32S3L
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "lerp_f32_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored in a tail window for input elements `x`, `y` and `z` (first, second and third input). -/
def bt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))

/-- The value stored in a full window for input elements `x`, `y` and `z`. -/
def vt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app2 (.fbin .sub {} .f32) y x) z x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))

instance_of ternss_f32_every_element bt vt

end Sol.S3LLerpF32
