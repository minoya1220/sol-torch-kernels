import Sol.F32NTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for a contiguous first input and a strided second input

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32N.binn_f32_every_element` for it. The theorem covers every launch shape meeting `F32NLaunch`.

* `bt`: the value stored in a tail window for input elements `x` (the second, contiguous input) and `y` (the first,
  strided input).
* `vt`: the value stored in a full window for input elements `x` (the second, contiguous input, a half of a 64-bit
  word) and `y` (the first, strided input). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32N
open Sol.F32 (BCongr)

namespace Sol.NxAddF32
def body : Stmt := stmt% (include_str "add_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) y x
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) y x
instance_of binn_f32_every_element bt vt
end Sol.NxAddF32

namespace Sol.NxDivF32
def body : Stmt := stmt% (include_str "div_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x
instance_of binn_f32_every_element bt vt
end Sol.NxDivF32

namespace Sol.NxMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
def vt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
instance_of binn_f32_every_element bt vt
end Sol.NxMaximumF32

namespace Sol.NxMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
def vt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
instance_of binn_f32_every_element bt vt
end Sol.NxMinimumF32

namespace Sol.NxMulF32
def body : Stmt := stmt% (include_str "mul_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) y x
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) y x
instance_of binn_f32_every_element bt vt
end Sol.NxMulF32

namespace Sol.NxSubF32
def body : Stmt := stmt% (include_str "sub_f32_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) y x
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) y x
instance_of binn_f32_every_element bt vt
end Sol.NxSubF32
