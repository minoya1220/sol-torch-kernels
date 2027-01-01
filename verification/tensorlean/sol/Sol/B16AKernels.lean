import Sol.B16ATheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, with its first input broadcast along the row

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.B16A.bcastA_b16_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `ut`: the value stored for the vector element `x` (second argument) and the broadcast element `y` (first argument),
  16-bit cells.
* `vf`: the value stored in 32-bit output cell `j` of a full window, for the vector input's cell `x`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.B16A
open Sol.AddSym (BCongr)

namespace Sol.BaAdd
def body : Stmt := stmt% (include_str "add_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaAdd

namespace Sol.BaAddF16
def body : Stmt := stmt% (include_str "add_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaAddF16

namespace Sol.BaDiv
def body : Stmt := stmt% (include_str "div_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x))
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))
  | 1 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))
  | 2 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))
  | _ => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))
instance_of bcastA_b16_every_element ut vf
end Sol.BaDiv

namespace Sol.BaDivF16
def body : Stmt := stmt% (include_str "div_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x))
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)))
  | 1 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)))
  | 2 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)))
  | _ => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)))
instance_of bcastA_b16_every_element ut vf
end Sol.BaDivF16

namespace Sol.BaMaximum
def body : Stmt := stmt% (include_str "maximum_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMaximum

namespace Sol.BaMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f16 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMaximumF16

namespace Sol.BaMinimum
def body : Stmt := stmt% (include_str "minimum_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMinimum

namespace Sol.BaMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .f16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMinimumF16

namespace Sol.BaMul
def body : Stmt := stmt% (include_str "mul_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMul

namespace Sol.BaMulF16
def body : Stmt := stmt% (include_str "mul_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaMulF16

namespace Sol.BaSub
def body : Stmt := stmt% (include_str "sub_bf16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .bf16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaSub

namespace Sol.BaSubF16
def body : Stmt := stmt% (include_str "sub_f16_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .f16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .f16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .f16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .sub {} .f16) y (.app1 (.hi .b32) x))
instance_of bcastA_b16_every_element ut vf
end Sol.BaSubF16
