import Sol.B16BTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The bf16 and fp16 elementwise kernels, with its second input broadcast along the row

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.B16B.bcast_b16_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `ut`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells.
* `vf`: the value stored in 32-bit output cell `j` of a full window, for the first input's cell `x`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.B16B
open Sol.AddSym (BCongr)

namespace Sol.BcAdd
def body : Stmt := stmt% (include_str "add_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
instance_of bcast_b16_every_element ut vf
end Sol.BcAdd

namespace Sol.BcAddF16
def body : Stmt := stmt% (include_str "add_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .f16) y (.app1 (.hi .b32) x))
instance_of bcast_b16_every_element ut vf
end Sol.BcAddF16

namespace Sol.BcDiv
def body : Stmt := stmt% (include_str "div_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
  | 1 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
  | 2 => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
  | _ => fun x y => .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .bf16) .w32 .w16) y))
instance_of bcast_b16_every_element ut vf
end Sol.BcDiv

namespace Sol.BcDivF16
def body : Stmt := stmt% (include_str "div_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (.flt .f16) (.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) x) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
  | 1 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
  | 2 => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
  | _ => fun x y => .app2 (.cvtPack .f16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (.flt .f32) (.flt .f16) .w32 .w16) y))
instance_of bcast_b16_every_element ut vf
end Sol.BcDivF16

namespace Sol.BcMaximum
def body : Stmt := stmt% (include_str "maximum_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
instance_of bcast_b16_every_element ut vf
end Sol.BcMaximum

namespace Sol.BcMaximumF16
def body : Stmt := stmt% (include_str "maximum_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
instance_of bcast_b16_every_element ut vf
end Sol.BcMaximumF16

namespace Sol.BcMinimum
def body : Stmt := stmt% (include_str "minimum_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
instance_of bcast_b16_every_element ut vf
end Sol.BcMinimum

namespace Sol.BcMinimumF16
def body : Stmt := stmt% (include_str "minimum_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.lo .b32) x) y) y (.app1 (.lo .b32) x))) (.app3 .selp (.app2 (.fsetp .nan true .f16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f16 false) (.app1 (.hi .b32) x) y) y (.app1 (.hi .b32) x)))
instance_of bcast_b16_every_element ut vf
end Sol.BcMinimumF16

namespace Sol.BcMul
def body : Stmt := stmt% (include_str "mul_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) y (.app1 (.hi .b32) x))
instance_of bcast_b16_every_element ut vf
end Sol.BcMul

namespace Sol.BcMulF16
def body : Stmt := stmt% (include_str "mul_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .mul {} .f16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .f16) y (.app1 (.hi .b32) x))
instance_of bcast_b16_every_element ut vf
end Sol.BcMulF16

namespace Sol.BcSub
def body : Stmt := stmt% (include_str "sub_bf16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .bf16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) x) y)
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) x) y)
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) x) y)
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .bf16) (.app1 (.hi .b32) x) y)
instance_of bcast_b16_every_element ut vf
end Sol.BcSub

namespace Sol.BcSubF16
def body : Stmt := stmt% (include_str "sub_f16_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f16) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) x) y)
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) x) y)
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) x) y)
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .sub {} .f16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .sub {} .f16) (.app1 (.hi .b32) x) y)
instance_of bcast_b16_every_element ut vf
end Sol.BcSubF16
