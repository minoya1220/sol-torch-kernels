import Sol.V1HTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1H.v1_b16_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1H
open Sol.AddSym (BCongr)

namespace Sol.W1Add
def body : Stmt := stmt% (include_str "add_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y
instance_of v1_b16_every_element u
end Sol.W1Add

namespace Sol.W1AddF16
def body : Stmt := stmt% (include_str "add_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) x y
instance_of v1_b16_every_element u
end Sol.W1AddF16

namespace Sol.W1Div
def body : Stmt := stmt% (include_str "div_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
instance_of v1_b16_every_element u
end Sol.W1Div

namespace Sol.W1DivF16
def body : Stmt := stmt% (include_str "div_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
instance_of v1_b16_every_element u
end Sol.W1DivF16

namespace Sol.W1Maximum
def body : Stmt := stmt% (include_str "maximum_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)
instance_of v1_b16_every_element u
end Sol.W1Maximum

namespace Sol.W1MaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)
instance_of v1_b16_every_element u
end Sol.W1MaximumF16

namespace Sol.W1Minimum
def body : Stmt := stmt% (include_str "minimum_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)
instance_of v1_b16_every_element u
end Sol.W1Minimum

namespace Sol.W1MinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)
instance_of v1_b16_every_element u
end Sol.W1MinimumF16

namespace Sol.W1Mul
def body : Stmt := stmt% (include_str "mul_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x y
instance_of v1_b16_every_element u
end Sol.W1Mul

namespace Sol.W1MulF16
def body : Stmt := stmt% (include_str "mul_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x y
instance_of v1_b16_every_element u
end Sol.W1MulF16

namespace Sol.W1Sub
def body : Stmt := stmt% (include_str "sub_bf16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) x y
instance_of v1_b16_every_element u
end Sol.W1Sub

namespace Sol.W1SubF16
def body : Stmt := stmt% (include_str "sub_f16_v1.ptx")
def u (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y
instance_of v1_b16_every_element u
end Sol.W1SubF16
