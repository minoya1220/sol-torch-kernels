import Sol.V1Theorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1.v1_f32_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1
open Sol.F32 (BCongr)

namespace Sol.W1AddF32
def body : Stmt := stmt% (include_str "add_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
instance_of v1_f32_every_element u
end Sol.W1AddF32

namespace Sol.W1DivF32
def body : Stmt := stmt% (include_str "div_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
instance_of v1_f32_every_element u
end Sol.W1DivF32

namespace Sol.W1MaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of v1_f32_every_element u
end Sol.W1MaximumF32

namespace Sol.W1MinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of v1_f32_every_element u
end Sol.W1MinimumF32

namespace Sol.W1MulF32
def body : Stmt := stmt% (include_str "mul_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
instance_of v1_f32_every_element u
end Sol.W1MulF32

namespace Sol.W1SubF32
def body : Stmt := stmt% (include_str "sub_f32_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
instance_of v1_f32_every_element u
end Sol.W1SubF32
