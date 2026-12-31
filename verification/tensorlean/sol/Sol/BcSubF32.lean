import Sol.F32BTheorem
import Sol.Instance

/-! The fp32 `sub` elementwise kernel with its second input broadcast along the row is correct for every launch shape
meeting the preconditions, as an instance of `Sol.F32B.bcast_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BcSubF32
open Sol.F32B
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "sub_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .sub {} .f32) x y

/-- The value stored in vector lane `j`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | 1 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | 2 => fun x y => .app2 (.fbin .sub {} .f32) x y
  | _ => fun x y => .app2 (.fbin .sub {} .f32) x y

instance_of bcast_f32_every_element ut vf

end Sol.BcSubF32
