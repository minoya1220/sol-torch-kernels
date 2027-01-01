import Sol.F32QTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32Q.unop_o2_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for one input element `x` (32-bit). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32Q
open Sol.F32U (UCongr vecSpec tailSpec)
open Sol.F32O (off)

namespace Sol.Q2AbsF32
def body : Stmt := stmt% (include_str "abs_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .abs {} .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2AbsF32

namespace Sol.Q2CeilF32
def body : Stmt := stmt% (include_str "ceil_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_o2_every_element ut
end Sol.Q2CeilF32

namespace Sol.Q2Exp2F32
def body : Stmt := stmt% (include_str "exp2_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2Exp2F32

namespace Sol.Q2FloorF32
def body : Stmt := stmt% (include_str "floor_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_o2_every_element ut
end Sol.Q2FloorF32

namespace Sol.Q2HardsigmoidF32
def body : Stmt := stmt% (include_str "hardsigmoid_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128)))) (.const 1042983595)
instance_of unop_o2_every_element ut
end Sol.Q2HardsigmoidF32

namespace Sol.Q2HardswishF32
def body : Stmt := stmt% (include_str "hardswish_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))))) (.const 1042983595)
instance_of unop_o2_every_element ut
end Sol.Q2HardswishF32

namespace Sol.Q2LeakyReluF32
def body : Stmt := stmt% (include_str "leaky_relu_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))
instance_of unop_o2_every_element ut
end Sol.Q2LeakyReluF32

namespace Sol.Q2NegF32
def body : Stmt := stmt% (include_str "neg_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2NegF32

namespace Sol.Q2ReciprocalF32
def body : Stmt := stmt% (include_str "reciprocal_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rcp {} .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2ReciprocalF32

namespace Sol.Q2ReluF32
def body : Stmt := stmt% (include_str "relu_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f32 false) x (.const 0)) (.const 0) x
instance_of unop_o2_every_element ut
end Sol.Q2ReluF32

namespace Sol.Q2RoundF32
def body : Stmt := stmt% (include_str "round_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_o2_every_element ut
end Sol.Q2RoundF32

namespace Sol.Q2RsqrtF32
def body : Stmt := stmt% (include_str "rsqrt_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2RsqrtF32

namespace Sol.Q2SqrtF32
def body : Stmt := stmt% (include_str "sqrt_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .sqrt {} .f32) x
instance_of unop_o2_every_element ut
end Sol.Q2SqrtF32

namespace Sol.Q2SquareF32
def body : Stmt := stmt% (include_str "square_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x x
instance_of unop_o2_every_element ut
end Sol.Q2SquareF32

namespace Sol.Q2TruncF32
def body : Stmt := stmt% (include_str "trunc_f32_o2.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_o2_every_element ut
end Sol.Q2TruncF32
