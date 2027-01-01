import Sol.UsBTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, compiled for an input with any row stride

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.UsB.unops_b16_every_element` for it. The theorem covers every launch shape meeting `UsLaunch`.

* `ut`: the value stored for one input element `x` (a 16-bit cell).
* `pt`: the value stored in a 32-bit output cell for input elements `x` (low half) and `y` (high half). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.UsB
open Sol.UnSym (UCongr)
open Sol.AddSym (BCongr)

namespace Sol.UsAbs
def body : Stmt := stmt% (include_str "abs_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsAbs

namespace Sol.UsAbsF16
def body : Stmt := stmt% (include_str "abs_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsAbsF16

namespace Sol.UsCeil
def body : Stmt := stmt% (include_str "ceil_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x) (.app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsCeil

namespace Sol.UsCeilF16
def body : Stmt := stmt% (include_str "ceil_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) x) (.app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsCeilF16

namespace Sol.UsExp2
def body : Stmt := stmt% (include_str "exp2_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsExp2

namespace Sol.UsExp2F16
def body : Stmt := stmt% (include_str "exp2_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsExp2F16

namespace Sol.UsFloor
def body : Stmt := stmt% (include_str "floor_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x) (.app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsFloor

namespace Sol.UsFloorF16
def body : Stmt := stmt% (include_str "floor_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) x) (.app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsFloorF16

namespace Sol.UsHardsigmoid
def body : Stmt := stmt% (include_str "hardsigmoid_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
instance_of unops_b16_every_element ut pt
end Sol.UsHardsigmoid

namespace Sol.UsHardsigmoidF16
def body : Stmt := stmt% (include_str "hardsigmoid_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
instance_of unops_b16_every_element ut pt
end Sol.UsHardsigmoidF16

namespace Sol.UsHardswish
def body : Stmt := stmt% (include_str "hardswish_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.const 1042983595))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.const 1042983595))
instance_of unops_b16_every_element ut pt
end Sol.UsHardswish

namespace Sol.UsHardswishF16
def body : Stmt := stmt% (include_str "hardswish_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x)) (.const 1042983595))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x)) (.const 1042983595))
instance_of unops_b16_every_element ut pt
end Sol.UsHardswishF16

namespace Sol.UsLeakyRelu
def body : Stmt := stmt% (include_str "leaky_relu_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1008981770)))
def pt (x y : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) y (.const 0)) y (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.const 1008981770))))
instance_of unops_b16_every_element ut pt
end Sol.UsLeakyRelu

namespace Sol.UsLeakyReluF16
def body : Stmt := stmt% (include_str "leaky_relu_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1008981770)))
def pt (x y : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) y (.const 0)) y (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.const 1008981770))))
instance_of unops_b16_every_element ut pt
end Sol.UsLeakyReluF16

namespace Sol.UsNeg
def body : Stmt := stmt% (include_str "neg_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .bf16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.fun1 .neg {} .bf16) x) (.app1 (.fun1 .neg {} .bf16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsNeg

namespace Sol.UsNegF16
def body : Stmt := stmt% (include_str "neg_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.fun1 .neg {} .f16) x) (.app1 (.fun1 .neg {} .f16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsNegF16

namespace Sol.UsReciprocal
def body : Stmt := stmt% (include_str "reciprocal_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsReciprocal

namespace Sol.UsReciprocalF16
def body : Stmt := stmt% (include_str "reciprocal_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsReciprocalF16

namespace Sol.UsRelu
def body : Stmt := stmt% (include_str "relu_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .bf16 false) x (.const 0)) (.const 0) x
def pt (x y : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x (.const 0)) (.const 0) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.const 0)) (.const 0) y)
instance_of unops_b16_every_element ut pt
end Sol.UsRelu

namespace Sol.UsReluF16
def body : Stmt := stmt% (include_str "relu_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f16 false) x (.const 0)) (.const 0) x
def pt (x y : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .le false .f16 false) x (.const 0)) (.const 0) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.const 0)) (.const 0) y)
instance_of unops_b16_every_element ut pt
end Sol.UsReluF16

namespace Sol.UsRound
def body : Stmt := stmt% (include_str "round_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsRound

namespace Sol.UsRoundF16
def body : Stmt := stmt% (include_str "round_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsRoundF16

namespace Sol.UsRsqrt
def body : Stmt := stmt% (include_str "rsqrt_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsRsqrt

namespace Sol.UsRsqrtF16
def body : Stmt := stmt% (include_str "rsqrt_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsRsqrtF16

namespace Sol.UsSqrt
def body : Stmt := stmt% (include_str "sqrt_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsSqrt

namespace Sol.UsSqrtF16
def body : Stmt := stmt% (include_str "sqrt_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def pt (x y : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
instance_of unops_b16_every_element ut pt
end Sol.UsSqrtF16

namespace Sol.UsSquare
def body : Stmt := stmt% (include_str "square_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) x x) (.app2 (.fbin .mul {} .bf16) y y)
instance_of unops_b16_every_element ut pt
end Sol.UsSquare

namespace Sol.UsSquareF16
def body : Stmt := stmt% (include_str "square_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) x x) (.app2 (.fbin .mul {} .f16) y y)
instance_of unops_b16_every_element ut pt
end Sol.UsSquareF16

namespace Sol.UsTrunc
def body : Stmt := stmt% (include_str "trunc_bf16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x) (.app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsTrunc

namespace Sol.UsTruncF16
def body : Stmt := stmt% (include_str "trunc_f16_s.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) x) (.app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) y)
instance_of unops_b16_every_element ut pt
end Sol.UsTruncF16
