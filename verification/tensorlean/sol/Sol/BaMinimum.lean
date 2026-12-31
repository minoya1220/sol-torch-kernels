import Sol.B16ATheorem
import Sol.Instance

/-! The bf16 `minimum` elementwise kernel with its first input broadcast along the row is correct for every launch
shape meeting the preconditions, as an instance of `Sol.B16A.bcastA_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.BaMinimum
open Sol.B16A
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "minimum_bf16_bc01.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for the vector element `x` (second argument) and the broadcast element `y` (first
argument), 16-bit cells. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y x) x y)

/-- The value stored in 32-bit output cell `j` of a full window, for the vector input's cell `x`. -/
def vf : Nat → SymTerm → SymTerm → SymTerm
  | 0 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 1 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | 2 => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))
  | _ => fun x y => .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) y (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) y))

instance_of bcastA_b16_every_element ut vf

end Sol.BaMinimum
