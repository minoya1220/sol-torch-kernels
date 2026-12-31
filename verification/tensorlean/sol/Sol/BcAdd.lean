import Sol.B16BTheorem
import Sol.Instance

/-! The bf16 `add` elementwise kernel with its second input broadcast along the row is correct for every launch shape
meeting the preconditions, as an instance of `Sol.B16B.bcast_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BcAdd
open Sol.B16B
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "add_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y

/-- The value stored in 32-bit output cell `j` of a full window, for the first input's cell `x`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) x) y) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 1 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | 2 => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))
  | _ => fun x y => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .add {} .bf16) y (.app1 (.hi .b32) x))

instance_of bcast_b16_every_element ut vf

end Sol.BcAdd
