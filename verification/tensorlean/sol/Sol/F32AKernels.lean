import Sol.F32ATheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, with its first input broadcast along the row

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32A.bcastA_f32_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `ut`: the value stored for the vector element `x` (second argument) and the broadcast element `y` (first argument),
  32-bit.
* `vf`: the value stored in vector lane `j`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32A
open Sol.F32 (BCongr)

namespace Sol.BaAddF32
def body : Stmt := stmt% (include_str "add_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .add {} .f32) y x
  | 1 => fun x y => .app2 (.fbin .add {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .add {} .f32) y x
  | _ => fun x y => .app2 (.fbin .add {} .f32) y x
instance_of bcastA_f32_every_element ut vf
end Sol.BaAddF32

namespace Sol.BaDivF32
def body : Stmt := stmt% (include_str "div_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .div {} .f32) y x
  | 1 => fun x y => .app2 (.fbin .div {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .div {} .f32) y x
  | _ => fun x y => .app2 (.fbin .div {} .f32) y x
instance_of bcastA_f32_every_element ut vf
end Sol.BaDivF32

namespace Sol.BaMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .f32 false) y x) x y)
instance_of bcastA_f32_every_element ut vf
end Sol.BaMaximumF32

namespace Sol.BaMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .f32 false) y x) x y)
instance_of bcastA_f32_every_element ut vf
end Sol.BaMinimumF32

namespace Sol.BaMulF32
def body : Stmt := stmt% (include_str "mul_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .mul {} .f32) y x
  | 1 => fun x y => .app2 (.fbin .mul {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .mul {} .f32) y x
  | _ => fun x y => .app2 (.fbin .mul {} .f32) y x
instance_of bcastA_f32_every_element ut vf
end Sol.BaMulF32

namespace Sol.BaSubF32
def body : Stmt := stmt% (include_str "sub_f32_bc01.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) y x
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .sub {} .f32) y x
  | 1 => fun x y => .app2 (.fbin .sub {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .sub {} .f32) y x
  | _ => fun x y => .app2 (.fbin .sub {} .f32) y x
instance_of bcastA_f32_every_element ut vf
end Sol.BaSubF32
