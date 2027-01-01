import Sol.F32XTheoremCCS
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, with mixed strides (input 1 contiguous, input 2 contiguous, input 3 strided)

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32XCCS.ternx_f32_every_element` for it. The theorem covers every launch shape meeting `F32XLaunch`.

* `bt`: the value stored in a tail window for input elements `x`, `y`, `z` (first, second, third input).
* `vt`: the value stored in a full window for the three operands `x`, `y`, `z`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32XCCS
open Sol.F32T (TCongr)

namespace Sol.XAddcdivF32CCS
def body : Stmt := stmt% (include_str "addcdiv_f32_ccs.ptx")
def bt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)
def vt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)
instance_of ternx_f32_every_element bt vt
end Sol.XAddcdivF32CCS

namespace Sol.XAddcmulF32CCS
def body : Stmt := stmt% (include_str "addcmul_f32_ccs.ptx")
def bt (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x
def vt (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) z y x
instance_of ternx_f32_every_element bt vt
end Sol.XAddcmulF32CCS

namespace Sol.XClampF32CCS
def body : Stmt := stmt% (include_str "clamp_f32_ccs.ptx")
def bt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)))
def vt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)))
instance_of ternx_f32_every_element bt vt
end Sol.XClampF32CCS

namespace Sol.XLerpF32CCS
def body : Stmt := stmt% (include_str "lerp_f32_ccs.ptx")
def bt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))
def vt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z) (.app2 (.fbin .sub {} .f32) y x)))
instance_of ternx_f32_every_element bt vt
end Sol.XLerpF32CCS
