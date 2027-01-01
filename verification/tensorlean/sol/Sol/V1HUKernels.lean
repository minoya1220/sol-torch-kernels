import Sol.V1HUTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1HU.v1u_b16_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input element `x`, 16-bit cell. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1HU
open Sol.UnSym (UCongr)

namespace Sol.W1Abs
def body : Stmt := stmt% (include_str "abs_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Abs

namespace Sol.W1AbsF16
def body : Stmt := stmt% (include_str "abs_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1AbsF16

namespace Sol.W1Ceil
def body : Stmt := stmt% (include_str "ceil_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1Ceil

namespace Sol.W1CeilF16
def body : Stmt := stmt% (include_str "ceil_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1CeilF16

namespace Sol.W1Exp2
def body : Stmt := stmt% (include_str "exp2_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Exp2

namespace Sol.W1Exp2F16
def body : Stmt := stmt% (include_str "exp2_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Exp2F16

namespace Sol.W1Floor
def body : Stmt := stmt% (include_str "floor_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1Floor

namespace Sol.W1FloorF16
def body : Stmt := stmt% (include_str "floor_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1FloorF16

namespace Sol.W1Hardsigmoid
def body : Stmt := stmt% (include_str "hardsigmoid_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
instance_of v1u_b16_every_element u
end Sol.W1Hardsigmoid

namespace Sol.W1HardsigmoidF16
def body : Stmt := stmt% (include_str "hardsigmoid_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
instance_of v1u_b16_every_element u
end Sol.W1HardsigmoidF16

namespace Sol.W1Hardswish
def body : Stmt := stmt% (include_str "hardswish_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.const 1042983595))
instance_of v1u_b16_every_element u
end Sol.W1Hardswish

namespace Sol.W1HardswishF16
def body : Stmt := stmt% (include_str "hardswish_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x)) (.const 1042983595))
instance_of v1u_b16_every_element u
end Sol.W1HardswishF16

namespace Sol.W1LeakyRelu
def body : Stmt := stmt% (include_str "leaky_relu_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1008981770)))
instance_of v1u_b16_every_element u
end Sol.W1LeakyRelu

namespace Sol.W1LeakyReluF16
def body : Stmt := stmt% (include_str "leaky_relu_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1008981770)))
instance_of v1u_b16_every_element u
end Sol.W1LeakyReluF16

namespace Sol.W1Neg
def body : Stmt := stmt% (include_str "neg_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .bf16) x
instance_of v1u_b16_every_element u
end Sol.W1Neg

namespace Sol.W1NegF16
def body : Stmt := stmt% (include_str "neg_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f16) x
instance_of v1u_b16_every_element u
end Sol.W1NegF16

namespace Sol.W1Reciprocal
def body : Stmt := stmt% (include_str "reciprocal_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Reciprocal

namespace Sol.W1ReciprocalF16
def body : Stmt := stmt% (include_str "reciprocal_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1ReciprocalF16

namespace Sol.W1Relu
def body : Stmt := stmt% (include_str "relu_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .bf16 false) x (.const 0)) (.const 0) x
instance_of v1u_b16_every_element u
end Sol.W1Relu

namespace Sol.W1ReluF16
def body : Stmt := stmt% (include_str "relu_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f16 false) x (.const 0)) (.const 0) x
instance_of v1u_b16_every_element u
end Sol.W1ReluF16

namespace Sol.W1Round
def body : Stmt := stmt% (include_str "round_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Round

namespace Sol.W1RoundF16
def body : Stmt := stmt% (include_str "round_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1RoundF16

namespace Sol.W1Rsqrt
def body : Stmt := stmt% (include_str "rsqrt_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Rsqrt

namespace Sol.W1RsqrtF16
def body : Stmt := stmt% (include_str "rsqrt_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1RsqrtF16

namespace Sol.W1Sqrt
def body : Stmt := stmt% (include_str "sqrt_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1Sqrt

namespace Sol.W1SqrtF16
def body : Stmt := stmt% (include_str "sqrt_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1u_b16_every_element u
end Sol.W1SqrtF16

namespace Sol.W1Square
def body : Stmt := stmt% (include_str "square_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x x
instance_of v1u_b16_every_element u
end Sol.W1Square

namespace Sol.W1SquareF16
def body : Stmt := stmt% (include_str "square_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x x
instance_of v1u_b16_every_element u
end Sol.W1SquareF16

namespace Sol.W1Trunc
def body : Stmt := stmt% (include_str "trunc_bf16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1Trunc

namespace Sol.W1TruncF16
def body : Stmt := stmt% (include_str "trunc_f16_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) x
instance_of v1u_b16_every_element u
end Sol.W1TruncF16
