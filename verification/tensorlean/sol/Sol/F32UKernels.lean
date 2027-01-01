import Sol.F32UTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32U.unop_f32_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for one input element `x` (32-bit). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32U

namespace Sol.UnAbsF32
def body : Stmt := stmt% (include_str "abs_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .abs {} .f32) x
instance_of unop_f32_every_element ut
end Sol.UnAbsF32

namespace Sol.UnCeilF32
def body : Stmt := stmt% (include_str "ceil_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_f32_every_element ut
end Sol.UnCeilF32

namespace Sol.UnExp2F32
def body : Stmt := stmt% (include_str "exp2_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unop_f32_every_element ut
end Sol.UnExp2F32

namespace Sol.UnFloorF32
def body : Stmt := stmt% (include_str "floor_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_f32_every_element ut
end Sol.UnFloorF32

namespace Sol.UnHardsigmoidF32
def body : Stmt := stmt% (include_str "hardsigmoid_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128)))) (.const 1042983595)
instance_of unop_f32_every_element ut
end Sol.UnHardsigmoidF32

namespace Sol.UnHardswishF32
def body : Stmt := stmt% (include_str "hardswish_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))))) (.const 1042983595)
instance_of unop_f32_every_element ut
end Sol.UnHardswishF32

namespace Sol.UnLeakyReluF32
def body : Stmt := stmt% (include_str "leaky_relu_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))
instance_of unop_f32_every_element ut
end Sol.UnLeakyReluF32

namespace Sol.UnNegF32
def body : Stmt := stmt% (include_str "neg_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f32) x
instance_of unop_f32_every_element ut
end Sol.UnNegF32

namespace Sol.UnReciprocalF32
def body : Stmt := stmt% (include_str "reciprocal_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rcp {} .f32) x
instance_of unop_f32_every_element ut
end Sol.UnReciprocalF32

namespace Sol.UnReluF32
def body : Stmt := stmt% (include_str "relu_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f32 false) x (.const 0)) (.const 0) x
instance_of unop_f32_every_element ut
end Sol.UnReluF32

namespace Sol.UnRoundF32
def body : Stmt := stmt% (include_str "round_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_f32_every_element ut
end Sol.UnRoundF32

namespace Sol.UnRsqrtF32
def body : Stmt := stmt% (include_str "rsqrt_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unop_f32_every_element ut
end Sol.UnRsqrtF32

namespace Sol.UnSqrtF32
def body : Stmt := stmt% (include_str "sqrt_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .sqrt {} .f32) x
instance_of unop_f32_every_element ut
end Sol.UnSqrtF32

namespace Sol.UnSquareF32
def body : Stmt := stmt% (include_str "square_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x x
instance_of unop_f32_every_element ut
end Sol.UnSquareF32

namespace Sol.UnTruncF32
def body : Stmt := stmt% (include_str "trunc_f32.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unop_f32_every_element ut
end Sol.UnTruncF32
