import Sol.T16STheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 elementwise kernels, compiled for three inputs that all have any row stride (vector width 8)

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.T16S.ternss_b16_every_element` for it. The theorem covers every launch shape meeting `T16SLaunch`.

* `ut`: the value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of `e`), 16-bit cells.
* `ht`: the value stored in a 32-bit cell for input elements `x0`, `y0`, `z0` (low half) and `x1`, `y1`, `z1` (high
  half) of `a`, `b` and `e`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.T16S
open Sol.T16 (TCongr)

namespace Sol.S3AddcdivBF16
def body : Stmt := stmt% (include_str "addcdiv_bf16_sss.ptx")
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) x (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z)))
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 (.ffmaMix {} .f32 .bf16) x1 (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y1) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z1))) (.app3 (.ffmaMix {} .f32 .bf16) x0 (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y0) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z0)))
instance_of ternss_b16_every_element ut ht
end Sol.S3AddcdivBF16

namespace Sol.S3AddcmulBF16
def body : Stmt := stmt% (include_str "addcmul_bf16_sss.ptx")
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) y z (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 (.ffmaMix {} .f32 .bf16) y1 z1 (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x1)) (.app3 (.ffmaMix {} .f32 .bf16) y0 z0 (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x0))
instance_of ternss_b16_every_element ut ht
end Sol.S3AddcmulBF16

namespace Sol.S3ClampBF16
def body : Stmt := stmt% (include_str "clamp_bf16_sss.ptx")
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)))
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z0 z0) z0 (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y0 y0) y0 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 y0) y0 x0)) z0) z0 (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y0 y0) y0 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 y0) y0 x0)))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z1 z1) z1 (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y1 y1) y1 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 y1) y1 x1)) z1) z1 (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y1 y1) y1 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 y1) y1 x1))))
instance_of ternss_b16_every_element ut ht
end Sol.S3ClampBF16

namespace Sol.S3LerpBF16
def body : Stmt := stmt% (include_str "lerp_bf16_sss.ptx")
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z))))))
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z1)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x1))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z1) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x1)) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x1))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z1)))))) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z0)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x0))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z0) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x0)) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x0))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z0))))))
instance_of ternss_b16_every_element ut ht
end Sol.S3LerpBF16
