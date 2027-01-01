import Sol.AddSymTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.AddSym.binop_bf16_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells.
* `vt`: the value stored for 32-bit input pairs `c` (of `a`) and `d` (of `b`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.AddSym

namespace Sol.EwAdd
def body : Stmt := stmt% (include_str "add_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .add {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwAdd

namespace Sol.EwAddF16
def body : Stmt := stmt% (include_str "add_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .add {} .f16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwAddF16

namespace Sol.EwDiv
def body : Stmt := stmt% (include_str "div_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
def vt (c d : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) d))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) d)))
instance_of binop_bf16_every_element ut vt
end Sol.EwDiv

namespace Sol.EwDivF16
def body : Stmt := stmt% (include_str "div_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
def vt (c d : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) d))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) d)))
instance_of binop_bf16_every_element ut vt
end Sol.EwDivF16

namespace Sol.EwMaximum
def body : Stmt := stmt% (include_str "maximum_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)
def vt (c d : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) d) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app1 (.lo .b32) c))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) d) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app1 (.hi .b32) c)))
instance_of binop_bf16_every_element ut vt
end Sol.EwMaximum

namespace Sol.EwMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)
def vt (c d : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) d) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app1 (.lo .b32) c))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) d) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app1 (.hi .b32) c)))
instance_of binop_bf16_every_element ut vt
end Sol.EwMaximumF16

namespace Sol.EwMinimum
def body : Stmt := stmt% (include_str "minimum_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)
def vt (c d : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) d) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app1 (.lo .b32) c))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) d) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app1 (.hi .b32) c)))
instance_of binop_bf16_every_element ut vt
end Sol.EwMinimum

namespace Sol.EwMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)
def vt (c d : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) d) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app1 (.lo .b32) c))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) d) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app1 (.hi .b32) c)))
instance_of binop_bf16_every_element ut vt
end Sol.EwMinimumF16

namespace Sol.EwMul
def body : Stmt := stmt% (include_str "mul_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .mul {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwMul

namespace Sol.EwMulF16
def body : Stmt := stmt% (include_str "mul_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .mul {} .f16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwMulF16

namespace Sol.EwSub
def body : Stmt := stmt% (include_str "sub_bf16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwSub

namespace Sol.EwSubF16
def body : Stmt := stmt% (include_str "sub_f16.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))
instance_of binop_bf16_every_element ut vt
end Sol.EwSubF16
