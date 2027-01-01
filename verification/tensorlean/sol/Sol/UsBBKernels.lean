import Sol.UsBBTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled for two inputs that both have any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.UsBB.binss_b16_every_element` for it. The theorem covers every launch shape meeting `UsBBLaunch`.

* `bt`: the value stored for input elements `x` (first input) and `y` (second input), both 16-bit cells.
* `qt`: the value stored in a 32-bit output cell: `x`, `y` are the low half's input elements (first and second input),
  `z`, `w` the high half's. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.UsBB
open Sol.AddSym (BCongr)

namespace Sol.SsAdd
def body : Stmt := stmt% (include_str "add_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) x y) (.app2 (.fbin .add {} .bf16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsAdd

namespace Sol.SsAddF16
def body : Stmt := stmt% (include_str "add_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) x y) (.app2 (.fbin .add {} .f16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsAddF16

namespace Sol.SsDiv
def body : Stmt := stmt% (include_str "div_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
def qt (x y z w : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) w)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
instance_of binss_b16_every_element bt qt
end Sol.SsDiv

namespace Sol.SsDivF16
def body : Stmt := stmt% (include_str "div_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
def qt (x y z w : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) z) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) w)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
instance_of binss_b16_every_element bt qt
end Sol.SsDivF16

namespace Sol.SsMaximum
def body : Stmt := stmt% (include_str "maximum_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)
def qt (x y z w : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) w w) w (.app3 .selp (.app2 (.fsetp .le false .bf16 false) z w) w z))
instance_of binss_b16_every_element bt qt
end Sol.SsMaximum

namespace Sol.SsMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)
def qt (x y z w : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) w w) w (.app3 .selp (.app2 (.fsetp .le false .f16 false) z w) w z))
instance_of binss_b16_every_element bt qt
end Sol.SsMaximumF16

namespace Sol.SsMinimum
def body : Stmt := stmt% (include_str "minimum_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)
def qt (x y z w : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) w w) w (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) z w) w z))
instance_of binss_b16_every_element bt qt
end Sol.SsMinimum

namespace Sol.SsMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)
def qt (x y z w : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) w w) w (.app3 .selp (.app2 (.fsetp .ge false .f16 false) z w) w z))
instance_of binss_b16_every_element bt qt
end Sol.SsMinimumF16

namespace Sol.SsMul
def body : Stmt := stmt% (include_str "mul_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) x y) (.app2 (.fbin .mul {} .bf16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsMul

namespace Sol.SsMulF16
def body : Stmt := stmt% (include_str "mul_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) x y) (.app2 (.fbin .mul {} .f16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsMulF16

namespace Sol.SsSub
def body : Stmt := stmt% (include_str "sub_bf16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) x y) (.app2 (.fbin .sub {} .bf16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsSub

namespace Sol.SsSubF16
def body : Stmt := stmt% (include_str "sub_f16_ss.ptx")
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y
def qt (x y z w : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) x y) (.app2 (.fbin .sub {} .f16) z w)
instance_of binss_b16_every_element bt qt
end Sol.SsSubF16
