import Sol.V1UTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1U.v1u_f32_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input element `x`, 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1U
open Sol.F32U (UCongr)

namespace Sol.W1AbsF32
def body : Stmt := stmt% (include_str "abs_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .abs {} .f32) x
instance_of v1u_f32_every_element u
end Sol.W1AbsF32

namespace Sol.W1CeilF32
def body : Stmt := stmt% (include_str "ceil_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of v1u_f32_every_element u
end Sol.W1CeilF32

namespace Sol.W1Exp2F32
def body : Stmt := stmt% (include_str "exp2_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of v1u_f32_every_element u
end Sol.W1Exp2F32

namespace Sol.W1FloorF32
def body : Stmt := stmt% (include_str "floor_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of v1u_f32_every_element u
end Sol.W1FloorF32

namespace Sol.W1HardsigmoidF32
def body : Stmt := stmt% (include_str "hardsigmoid_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128)))) (.const 1042983595)
instance_of v1u_f32_every_element u
end Sol.W1HardsigmoidF32

namespace Sol.W1HardswishF32
def body : Stmt := stmt% (include_str "hardswish_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))))) (.const 1042983595)
instance_of v1u_f32_every_element u
end Sol.W1HardswishF32

namespace Sol.W1LeakyReluF32
def body : Stmt := stmt% (include_str "leaky_relu_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))
instance_of v1u_f32_every_element u
end Sol.W1LeakyReluF32

namespace Sol.W1NegF32
def body : Stmt := stmt% (include_str "neg_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f32) x
instance_of v1u_f32_every_element u
end Sol.W1NegF32

namespace Sol.W1ReciprocalF32
def body : Stmt := stmt% (include_str "reciprocal_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .rcp {} .f32) x
instance_of v1u_f32_every_element u
end Sol.W1ReciprocalF32

namespace Sol.W1ReluF32
def body : Stmt := stmt% (include_str "relu_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f32 false) x (.const 0)) (.const 0) x
instance_of v1u_f32_every_element u
end Sol.W1ReluF32

namespace Sol.W1RoundF32
def body : Stmt := stmt% (include_str "round_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of v1u_f32_every_element u
end Sol.W1RoundF32

namespace Sol.W1RsqrtF32
def body : Stmt := stmt% (include_str "rsqrt_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of v1u_f32_every_element u
end Sol.W1RsqrtF32

namespace Sol.W1SqrtF32
def body : Stmt := stmt% (include_str "sqrt_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.fun1 .sqrt {} .f32) x
instance_of v1u_f32_every_element u
end Sol.W1SqrtF32

namespace Sol.W1SquareF32
def body : Stmt := stmt% (include_str "square_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x x
instance_of v1u_f32_every_element u
end Sol.W1SquareF32

namespace Sol.W1TruncF32
def body : Stmt := stmt% (include_str "trunc_f32_v1.ptx")
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of v1u_f32_every_element u
end Sol.W1TruncF32
