import Sol.V1HTTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled with vector width 1

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.V1HT.v1t_b16_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `u`: the value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 16-bit cells. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.V1HT
open Sol.F32T (TCongr)

namespace Sol.W1Addcdiv
def body : Stmt := stmt% (include_str "addcdiv_bf16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) x (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z)))
instance_of v1t_b16_every_element u
end Sol.W1Addcdiv

namespace Sol.W1AddcdivF16
def body : Stmt := stmt% (include_str "addcdiv_f16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .f16) x (.const 15360) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z)))
instance_of v1t_b16_every_element u
end Sol.W1AddcdivF16

namespace Sol.W1Addcmul
def body : Stmt := stmt% (include_str "addcmul_bf16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) y z (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of v1t_b16_every_element u
end Sol.W1Addcmul

namespace Sol.W1AddcmulF16
def body : Stmt := stmt% (include_str "addcmul_f16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .f16) y z (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of v1t_b16_every_element u
end Sol.W1AddcmulF16

namespace Sol.W1Clamp
def body : Stmt := stmt% (include_str "clamp_bf16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)))
instance_of v1t_b16_every_element u
end Sol.W1Clamp

namespace Sol.W1ClampF16
def body : Stmt := stmt% (include_str "clamp_f16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)))
instance_of v1t_b16_every_element u
end Sol.W1ClampF16

namespace Sol.W1Lerp
def body : Stmt := stmt% (include_str "lerp_bf16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z))))))
instance_of v1t_b16_every_element u
end Sol.W1Lerp

namespace Sol.W1LerpF16
def body : Stmt := stmt% (include_str "lerp_f16_v1.ptx")
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .f16) y (.const 15360) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x)) (.app3 (.ffmaMix {} .f32 .f16) y (.const 15360) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .f16) y (.const 15360) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z))))))
instance_of v1t_b16_every_element u
end Sol.W1LerpF16
