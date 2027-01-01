import Sol.B16MTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled for a contiguous first input and a strided second input

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.B16M.binm_b16_every_element` for it. The theorem covers every launch shape meeting `B16MLaunch`.

* `bt`: the value stored for input elements `x` (first input) and `y` (second input), both 16-bit cells.
* `vt`: the value stored in a 32-bit output cell: `x` is the first input's 32-bit cell (two elements), `y` and `z` the
  second input's elements behind the low and the high half. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.B16M
open Sol.AddSym (BCongr)

namespace Sol.MxAdd
def body : Stmt := stmt% (include_str "add_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) z (.app1 (.hi .b32) x))
instance_of binm_b16_every_element bt vt
end Sol.MxAdd

namespace Sol.MxAddF16
def body : Stmt := stmt% (include_str "add_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) z (.app1 (.hi .b32) x))
instance_of binm_b16_every_element bt vt
end Sol.MxAddF16

namespace Sol.MxDiv
def body : Stmt := stmt% (include_str "div_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
instance_of binm_b16_every_element bt vt
end Sol.MxDiv

namespace Sol.MxDivF16
def body : Stmt := stmt% (include_str "div_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
instance_of binm_b16_every_element bt vt
end Sol.MxDivF16

namespace Sol.MxMaximum
def body : Stmt := stmt% (include_str "maximum_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) z) z (.app1 (.hi .b32) x)))
instance_of binm_b16_every_element bt vt
end Sol.MxMaximum

namespace Sol.MxMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) z z) z (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) x) z) z (.app1 (.hi .b32) x)))
instance_of binm_b16_every_element bt vt
end Sol.MxMaximumF16

namespace Sol.MxMinimum
def body : Stmt := stmt% (include_str "minimum_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) x) z) z (.app1 (.hi .b32) x)))
instance_of binm_b16_every_element bt vt
end Sol.MxMinimum

namespace Sol.MxMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) x) z) z (.app1 (.hi .b32) x)))
instance_of binm_b16_every_element bt vt
end Sol.MxMinimumF16

namespace Sol.MxMul
def body : Stmt := stmt% (include_str "mul_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) z (.app1 (.hi .b32) x))
instance_of binm_b16_every_element bt vt
end Sol.MxMul

namespace Sol.MxMulF16
def body : Stmt := stmt% (include_str "mul_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) z (.app1 (.hi .b32) x))
instance_of binm_b16_every_element bt vt
end Sol.MxMulF16

namespace Sol.MxSub
def body : Stmt := stmt% (include_str "sub_bf16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) x) z)
instance_of binm_b16_every_element bt vt
end Sol.MxSub

namespace Sol.MxSubF16
def body : Stmt := stmt% (include_str "sub_f16_cs.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) x) z)
instance_of binm_b16_every_element bt vt
end Sol.MxSubF16
