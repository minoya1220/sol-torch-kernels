import Sol.F32OTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32O.binop_o2_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32O
open Sol.F32 (BCongr vecSpec tailSpec env0)

namespace Sol.O2AddF32
def body : Stmt := stmt% (include_str "add_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
instance_of binop_o2_every_element ut
end Sol.O2AddF32

namespace Sol.O2DivF32
def body : Stmt := stmt% (include_str "div_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
instance_of binop_o2_every_element ut
end Sol.O2DivF32

namespace Sol.O2MaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of binop_o2_every_element ut
end Sol.O2MaximumF32

namespace Sol.O2MinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of binop_o2_every_element ut
end Sol.O2MinimumF32

namespace Sol.O2MulF32
def body : Stmt := stmt% (include_str "mul_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
instance_of binop_o2_every_element ut
end Sol.O2MulF32

namespace Sol.O2SubF32
def body : Stmt := stmt% (include_str "sub_f32_o2.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
instance_of binop_o2_every_element ut
end Sol.O2SubF32
