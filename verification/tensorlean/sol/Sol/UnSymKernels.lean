import Sol.UnSymTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 elementwise kernels

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.UnSym.unop_bf16_every_element` for it. The theorem covers every aligned launch shape.

* `ut`: the value stored for one input element `x` (a 16-bit cell).
* `vt`: the value stored for a 32-bit input pair `c`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.UnSym

namespace Sol.UnAbs
def body : Stmt := stmt% (include_str "abs_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnAbs

namespace Sol.UnAbsF16
def body : Stmt := stmt% (include_str "abs_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnAbsF16

namespace Sol.UnCeil
def body : Stmt := stmt% (include_str "ceil_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rp) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnCeil

namespace Sol.UnCeilF16
def body : Stmt := stmt% (include_str "ceil_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rp) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnCeilF16

namespace Sol.UnExp2
def body : Stmt := stmt% (include_str "exp2_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnExp2

namespace Sol.UnExp2F16
def body : Stmt := stmt% (include_str "exp2_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .ex2 { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnExp2F16

namespace Sol.UnFloor
def body : Stmt := stmt% (include_str "floor_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rm) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnFloor

namespace Sol.UnFloorF16
def body : Stmt := stmt% (include_str "floor_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rm) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnFloorF16

namespace Sol.UnHardsigmoid
def body : Stmt := stmt% (include_str "hardsigmoid_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)))) (.const 1042983595))
instance_of unop_bf16_every_element ut vt
end Sol.UnHardsigmoid

namespace Sol.UnHardsigmoidF16
def body : Stmt := stmt% (include_str "hardsigmoid_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.const 1042983595))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)))) (.const 1042983595))
instance_of unop_bf16_every_element ut vt
end Sol.UnHardsigmoidF16

namespace Sol.UnHardswish
def body : Stmt := stmt% (include_str "hardswish_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x)) (.const 1042983595))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c))) (.const 1042983595))
instance_of unop_bf16_every_element ut vt
end Sol.UnHardswish

namespace Sol.UnHardswishF16
def body : Stmt := stmt% (include_str "hardswish_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x)) (.const 1042983595))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.const 1042983595)) (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 .selp (.app2 (.fsetp .ge false .f32 false) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128))) (.const 1086324736)) (.const 1086324736) (.app3 .selp (.app2 (.fsetp .le false .f32 false) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)) (.const 0)) (.const 0) (.app2 (.fbin .add {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1077936128)))) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c))) (.const 1042983595))
instance_of unop_bf16_every_element ut vt
end Sol.UnHardswishF16

namespace Sol.UnLeakyRelu
def body : Stmt := stmt% (include_str "leaky_relu_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.const 1008981770)))
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) (.app1 (.lo .b32) c) (.const 0)) (.app1 (.lo .b32) c) (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) (.app1 (.hi .b32) c) (.const 0)) (.app1 (.hi .b32) c) (.app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1008981770))))
instance_of unop_bf16_every_element ut vt
end Sol.UnLeakyRelu

namespace Sol.UnLeakyReluF16
def body : Stmt := stmt% (include_str "leaky_relu_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.const 1008981770)))
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) (.app1 (.lo .b32) c) (.const 0)) (.app1 (.lo .b32) c) (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) (.app1 (.hi .b32) c) (.const 0)) (.app1 (.hi .b32) c) (.app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1008981770))))
instance_of unop_bf16_every_element ut vt
end Sol.UnLeakyReluF16

namespace Sol.UnNeg
def body : Stmt := stmt% (include_str "neg_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .bf16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.fun1 .neg {} .bf16) (.app1 (.lo .b32) c)) (.app1 (.fun1 .neg {} .bf16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnNeg

namespace Sol.UnNegF16
def body : Stmt := stmt% (include_str "neg_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.fun1 .neg {} .f16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.fun1 .neg {} .f16) (.app1 (.lo .b32) c)) (.app1 (.fun1 .neg {} .f16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnNegF16

namespace Sol.UnReciprocal
def body : Stmt := stmt% (include_str "reciprocal_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnReciprocal

namespace Sol.UnReciprocalF16
def body : Stmt := stmt% (include_str "reciprocal_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .rcp {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnReciprocalF16

namespace Sol.UnRelu
def body : Stmt := stmt% (include_str "relu_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .bf16 false) x (.const 0)) (.const 0) x
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) c) (.const 0)) (.const 0) (.app1 (.lo .b32) c)) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) c) (.const 0)) (.const 0) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnRelu

namespace Sol.UnReluF16
def body : Stmt := stmt% (include_str "relu_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f16 false) x (.const 0)) (.const 0) x
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) c) (.const 0)) (.const 0) (.app1 (.lo .b32) c)) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) c) (.const 0)) (.const 0) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnReluF16

namespace Sol.UnRound
def body : Stmt := stmt% (include_str "round_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnRound

namespace Sol.UnRoundF16
def body : Stmt := stmt% (include_str "round_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.cvtData (some .rn) {} (.flt .f32) (.flt .f32) .w32 .w32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnRoundF16

namespace Sol.UnRsqrt
def body : Stmt := stmt% (include_str "rsqrt_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnRsqrt

namespace Sol.UnRsqrtF16
def body : Stmt := stmt% (include_str "rsqrt_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .rsqrt { rnd := none, ftz := false, sat := false, approx := true, full := false } .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnRsqrtF16

namespace Sol.UnSqrt
def body : Stmt := stmt% (include_str "sqrt_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnSqrt

namespace Sol.UnSqrtF16
def body : Stmt := stmt% (include_str "sqrt_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vt (c : SymTerm) : SymTerm := .app2 (.cvtPack .f16x2) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) c))) (.app1 (.fun1 .sqrt {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)))
instance_of unop_bf16_every_element ut vt
end Sol.UnSqrtF16

namespace Sol.UnSquare
def body : Stmt := stmt% (include_str "square_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) c)) (.app2 (.fbin .mul {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnSquare

namespace Sol.UnSquareF16
def body : Stmt := stmt% (include_str "square_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) c)) (.app2 (.fbin .mul {} .f16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnSquareF16

namespace Sol.UnTrunc
def body : Stmt := stmt% (include_str "trunc_bf16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rz) {} (.flt .bf16) (.flt .bf16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnTrunc

namespace Sol.UnTruncF16
def body : Stmt := stmt% (include_str "trunc_f16.ptx")
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) x
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rz) {} (.flt .f16) (.flt .f16) .w16 .w16) (.app1 (.hi .b32) c))
instance_of unop_bf16_every_element ut vt
end Sol.UnTruncF16
