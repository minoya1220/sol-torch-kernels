import Sol.F32STheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for an input with any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32S.unops_f32_every_element` for it. The theorem covers every launch shape meeting `F32SLaunch`.

* `ut`: the value stored for one input element `x` (32-bit). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32S
open Sol.F32U (UCongr)

namespace Sol.UsAbsF32
def body : Stmt := stmt% (include_str "abs_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .abs {} .f32) x
instance_of unops_f32_every_element ut
end Sol.UsAbsF32

namespace Sol.UsCeilF32
def body : Stmt := stmt% (include_str "ceil_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unops_f32_every_element ut
end Sol.UsCeilF32

namespace Sol.UsExp2F32
def body : Stmt := stmt% (include_str "exp2_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unops_f32_every_element ut
end Sol.UsExp2F32

namespace Sol.UsFloorF32
def body : Stmt := stmt% (include_str "floor_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unops_f32_every_element ut
end Sol.UsFloorF32

namespace Sol.UsHardsigmoidF32
def body : Stmt := stmt% (include_str "hardsigmoid_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128)))) (.const 1042983595)
instance_of unops_f32_every_element ut
end Sol.UsHardsigmoidF32

namespace Sol.UsHardswishF32
def body : Stmt := stmt% (include_str "hardswish_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) x (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) x (.const 1077936128))))) (.const 1042983595)
instance_of unops_f32_every_element ut
end Sol.UsHardswishF32

namespace Sol.UsLeakyReluF32
def body : Stmt := stmt% (include_str "leaky_relu_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f32 false) x (.const 0)) x (.app2 (.fbin .mul {} .f32) x (.const 1008981770))
instance_of unops_f32_every_element ut
end Sol.UsLeakyReluF32

namespace Sol.UsNegF32
def body : Stmt := stmt% (include_str "neg_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f32) x
instance_of unops_f32_every_element ut
end Sol.UsNegF32

namespace Sol.UsReciprocalF32
def body : Stmt := stmt% (include_str "reciprocal_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rcp {} .f32) x
instance_of unops_f32_every_element ut
end Sol.UsReciprocalF32

namespace Sol.UsReluF32
def body : Stmt := stmt% (include_str "relu_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f32 false) x (.const 0)) (.const 0) x
instance_of unops_f32_every_element ut
end Sol.UsReluF32

namespace Sol.UsRoundF32
def body : Stmt := stmt% (include_str "round_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unops_f32_every_element ut
end Sol.UsRoundF32

namespace Sol.UsRsqrtF32
def body : Stmt := stmt% (include_str "rsqrt_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) x
instance_of unops_f32_every_element ut
end Sol.UsRsqrtF32

namespace Sol.UsSqrtF32
def body : Stmt := stmt% (include_str "sqrt_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .sqrt {} .f32) x
instance_of unops_f32_every_element ut
end Sol.UsSqrtF32

namespace Sol.UsSquareF32
def body : Stmt := stmt% (include_str "square_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x x
instance_of unops_f32_every_element ut
end Sol.UsSquareF32

namespace Sol.UsTruncF32
def body : Stmt := stmt% (include_str "trunc_f32_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f32) (.flt .f32) .w32 .w32) x
instance_of unops_f32_every_element ut
end Sol.UsTruncF32
