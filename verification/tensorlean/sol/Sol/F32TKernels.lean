import Sol.F32TTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32T.ternop_f32_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32T

namespace Sol.TernAddcdivF32
def body : Stmt := stmt% (include_str "addcdiv_f32.ptx")
def ut (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)
instance_of ternop_f32_every_element ut
end Sol.TernAddcdivF32

namespace Sol.TernAddcmulF32
def body : Stmt := stmt% (include_str "addcmul_f32.ptx")
def ut (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x
instance_of ternop_f32_every_element ut
end Sol.TernAddcmulF32

namespace Sol.TernClampF32
def body : Stmt := stmt% (include_str "clamp_f32.ptx")
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)))
instance_of ternop_f32_every_element ut
end Sol.TernClampF32

namespace Sol.TernLerpF32
def body : Stmt := stmt% (include_str "lerp_f32.ptx")
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))
instance_of ternop_f32_every_element ut
end Sol.TernLerpF32
