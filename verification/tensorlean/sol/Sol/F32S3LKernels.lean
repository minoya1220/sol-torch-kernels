import Sol.F32S3LTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for three inputs that all have any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32S3L.ternss_f32_every_element` for it. The theorem covers every launch shape meeting `F32S3Launch`.

* `bt`: the value stored in a tail window for input elements `x`, `y` and `z` (first, second and third input).
* `vt`: the value stored in a full window for input elements `x`, `y` and `z`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32S3L
open Sol.F32T (TCongr)

namespace Sol.S3LLerpF32
def body : Stmt := stmt% (include_str "lerp_f32_sss.ptx")
def bt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))
def vt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app2 (.fbin .sub {} .f32) y x) z x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))
instance_of ternss_f32_every_element bt vt
end Sol.S3LLerpF32
