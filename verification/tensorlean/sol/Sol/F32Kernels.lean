import Sol.F32Theorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32.binop_f32_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32

namespace Sol.EwAddF32
def body : Stmt := stmt% (include_str "add_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
instance_of binop_f32_every_element ut
end Sol.EwAddF32

namespace Sol.EwDivF32
def body : Stmt := stmt% (include_str "div_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
instance_of binop_f32_every_element ut
end Sol.EwDivF32

namespace Sol.EwMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of binop_f32_every_element ut
end Sol.EwMaximumF32

namespace Sol.EwMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of binop_f32_every_element ut
end Sol.EwMinimumF32

namespace Sol.EwMulF32
def body : Stmt := stmt% (include_str "mul_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
instance_of binop_f32_every_element ut
end Sol.EwMulF32

namespace Sol.EwSubF32
def body : Stmt := stmt% (include_str "sub_f32.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
instance_of binop_f32_every_element ut
end Sol.EwSubF32
