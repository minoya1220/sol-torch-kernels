import Sol.F32S3Theorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, compiled for three inputs that all have any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32S3.ternss_f32_every_element` for it. The theorem covers every launch shape meeting `F32S3Launch`.

* `tt`: the value stored for input elements `x`, `y` and `z` (first, second and third input), all 32-bit. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32S3
open Sol.F32T (TCongr)

namespace Sol.S3AddcdivF32
def body : Stmt := stmt% (include_str "addcdiv_f32_sss.ptx")
def tt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)
instance_of ternss_f32_every_element tt
end Sol.S3AddcdivF32

namespace Sol.S3AddcmulF32
def body : Stmt := stmt% (include_str "addcmul_f32_sss.ptx")
def tt (x y z : SymTerm) : SymTerm := .app3 (.ffma {} .f32) y z x
instance_of ternss_f32_every_element tt
end Sol.S3AddcmulF32

namespace Sol.S3ClampF32
def body : Stmt := stmt% (include_str "clamp_f32_sss.ptx")
def tt (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)))
instance_of ternss_f32_every_element tt
end Sol.S3ClampF32
