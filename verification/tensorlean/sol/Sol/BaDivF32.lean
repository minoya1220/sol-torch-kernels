import Sol.F32ATheorem
import Sol.Instance

/-! The fp32 `div` elementwise kernel with its first input broadcast along the row is correct for every launch shape
meeting the preconditions, as an instance of `Sol.F32A.bcastA_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BaDivF32
open Sol.F32A
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "div_f32_bc01.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for the vector element `x` (second argument) and the broadcast element `y`
(first argument), 32-bit. -/
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x

/-- The value stored in vector lane `j`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.fbin .div {} .f32) y x
  | 1 => fun x y => .app2 (.fbin .div {} .f32) y x
  | 2 => fun x y => .app2 (.fbin .div {} .f32) y x
  | _ => fun x y => .app2 (.fbin .div {} .f32) y x

instance_of bcastA_f32_every_element ut vf

end Sol.BaDivF32
