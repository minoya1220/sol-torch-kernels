import Sol.F32MTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for a contiguous first input and a strided second input

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32M.binm_f32_every_element` for it. The theorem covers every launch shape meeting `F32MLaunch`.

* `bt`: the value stored in a tail window for input elements `x` (first input) and `y` (second input).
* `vt`: the value stored in a full window for input elements `x` (first input, a half of a 64-bit word) and `y`
  (second input). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32M
open Sol.F32 (BCongr)

namespace Sol.MxAddF32
def body : Stmt := stmt% (include_str "add_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) y x
instance_of binm_f32_every_element bt vt
end Sol.MxAddF32

namespace Sol.MxDivF32
def body : Stmt := stmt% (include_str "div_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
instance_of binm_f32_every_element bt vt
end Sol.MxDivF32

namespace Sol.MxMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
def vt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of binm_f32_every_element bt vt
end Sol.MxMaximumF32

namespace Sol.MxMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
def vt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of binm_f32_every_element bt vt
end Sol.MxMinimumF32

namespace Sol.MxMulF32
def body : Stmt := stmt% (include_str "mul_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) y x
instance_of binm_f32_every_element bt vt
end Sol.MxMulF32

namespace Sol.MxSubF32
def body : Stmt := stmt% (include_str "sub_f32_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
instance_of binm_f32_every_element bt vt
end Sol.MxSubF32
