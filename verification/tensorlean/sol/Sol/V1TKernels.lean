import Sol.V1TTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1T.v1t_f32_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1T
open Sol.F32T (TCongr)

namespace Sol.W1AddcdivF32
def body : Stmt := stmt% (include_str "addcdiv_f32_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)
instance_of v1t_f32_every_element u
end Sol.W1AddcdivF32

namespace Sol.W1AddcmulF32
def body : Stmt := stmt% (include_str "addcmul_f32_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x
instance_of v1t_f32_every_element u
end Sol.W1AddcmulF32

namespace Sol.W1ClampF32
def body : Stmt := stmt% (include_str "clamp_f32_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)))
instance_of v1t_f32_every_element u
end Sol.W1ClampF32

namespace Sol.W1LerpF32
def body : Stmt := stmt% (include_str "lerp_f32_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z)))
instance_of v1t_f32_every_element u
end Sol.W1LerpF32
