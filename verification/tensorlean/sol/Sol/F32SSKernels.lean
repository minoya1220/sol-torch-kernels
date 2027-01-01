import Sol.F32SSTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for two inputs that both have any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32SS.binss_f32_every_element` for it. The theorem covers every launch shape meeting `F32SSLaunch`.

* `bt`: the value stored for input elements `x` (first input) and `y` (second input), both 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32SS
open Sol.F32 (BCongr)

namespace Sol.SsAddF32
def body : Stmt := stmt% (include_str "add_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
instance_of binss_f32_every_element bt
end Sol.SsAddF32

namespace Sol.SsDivF32
def body : Stmt := stmt% (include_str "div_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
instance_of binss_f32_every_element bt
end Sol.SsDivF32

namespace Sol.SsMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of binss_f32_every_element bt
end Sol.SsMaximumF32

namespace Sol.SsMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of binss_f32_every_element bt
end Sol.SsMinimumF32

namespace Sol.SsMulF32
def body : Stmt := stmt% (include_str "mul_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
instance_of binss_f32_every_element bt
end Sol.SsMulF32

namespace Sol.SsSubF32
def body : Stmt := stmt% (include_str "sub_f32_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
instance_of binss_f32_every_element bt
end Sol.SsSubF32
