import Sol.F32BTheorem
import Sol.Instance
import Sol.Ptx

/-!
# The fp32 elementwise kernels, with its second input broadcast along the row

Each namespace is one kernel: its PTX (`body`), what it stores, and `every_element`, the template's theorem
`Sol.F32B.bcast_f32_every_element` for it. The theorem covers every launch shape meeting the preconditions.

* `ut`: the value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit.
* `vf`: the value stored in vector lane `j`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.F32B
open Sol.F32 (BCongr)

namespace Sol.BcAddF32
def body : Stmt := stmt% (include_str "add_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .add {} .f32) x y
  | 1 => fun x y => .app2 (.fbin .add {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .add {} .f32) y x
  | _ => fun x y => .app2 (.fbin .add {} .f32) y x
instance_of bcast_f32_every_element ut vf
end Sol.BcAddF32

namespace Sol.BcDivF32
def body : Stmt := stmt% (include_str "div_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .div {} .f32) x y
  | 1 => fun x y => .app2 (.fbin .div {} .f32) x y
  | 2 => fun x y => .app2 (.fbin .div {} .f32) x y
  | _ => fun x y => .app2 (.fbin .div {} .f32) x y
instance_of bcast_f32_every_element ut vf
end Sol.BcDivF32

namespace Sol.BcMaximumF32
def body : Stmt := stmt% (include_str "maximum_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)
instance_of bcast_f32_every_element ut vf
end Sol.BcMaximumF32

namespace Sol.BcMinimumF32
def body : Stmt := stmt% (include_str "minimum_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
  | 1 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
  | 2 => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
  | _ => fun x y => .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .f32 false) x y) y x)
instance_of bcast_f32_every_element ut vf
end Sol.BcMinimumF32

namespace Sol.BcMulF32
def body : Stmt := stmt% (include_str "mul_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .f32) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .mul {} .f32) x y
  | 1 => fun x y => .app2 (.fbin .mul {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .mul {} .f32) y x
  | _ => fun x y => .app2 (.fbin .mul {} .f32) y x
instance_of bcast_f32_every_element ut vf
end Sol.BcMulF32

namespace Sol.BcSubF32
def body : Stmt := stmt% (include_str "sub_f32_bc10.ptx")
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | 1 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | 2 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | _ => fun x y => .app2 (.fbin .sub {} .f32) x y
instance_of bcast_f32_every_element ut vf
end Sol.BcSubF32
