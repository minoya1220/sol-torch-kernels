import Sol.B16NTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled for a strided first input and a contiguous second input

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.B16N.binn_b16_every_element` for it. The theorem covers every launch shape meeting `B16NLaunch`.

* `bt`: the value stored for input elements `x` (the second, contiguous input) and `y` (the first, strided input),
  both 16-bit cells.
* `vt`: the value stored in a 32-bit output cell: `x` is the second (contiguous) input's 32-bit cell (two elements),
  `y` and `z` the first (strided) input's elements behind the low and the high half. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.B16N
open Sol.AddSym (BCongr)

namespace Sol.NxAdd
def body : Stmt := stmt% (include_str "add_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxAdd

namespace Sol.NxAddF16
def body : Stmt := stmt% (include_str "add_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxAddF16

namespace Sol.NxDiv
def body : Stmt := stmt% (include_str "div_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))
instance_of binn_b16_every_element bt vt
end Sol.NxDiv

namespace Sol.NxDivF16
def body : Stmt := stmt% (include_str "div_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)))
instance_of binn_b16_every_element bt vt
end Sol.NxDivF16

namespace Sol.NxMaximum
def body : Stmt := stmt% (include_str "maximum_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y x) x y)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) z (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) z))
instance_of binn_b16_every_element bt vt
end Sol.NxMaximum

namespace Sol.NxMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f16 false) y x) x y)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) z (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) z))
instance_of binn_b16_every_element bt vt
end Sol.NxMaximumF16

namespace Sol.NxMinimum
def body : Stmt := stmt% (include_str "minimum_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y x) x y)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) z (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) z))
instance_of binn_b16_every_element bt vt
end Sol.NxMinimum

namespace Sol.NxMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y x) x y)
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) z (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) z))
instance_of binn_b16_every_element bt vt
end Sol.NxMinimumF16

namespace Sol.NxMul
def body : Stmt := stmt% (include_str "mul_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxMul

namespace Sol.NxMulF16
def body : Stmt := stmt% (include_str "mul_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxMulF16

namespace Sol.NxSub
def body : Stmt := stmt% (include_str "sub_bf16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .bf16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxSub

namespace Sol.NxSubF16
def body : Stmt := stmt% (include_str "sub_f16_sc.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) y x
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .f16) z (.app1 (.hi .b32) x))
instance_of binn_b16_every_element bt vt
end Sol.NxSubF16
