import Sol.AddSymTheorem
import Sol.Instance

/-! The bf16 `add` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.AddSym.binop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.EwAdd
open Sol.AddSym

def body : Stmt := stmt_of% (include_str "add_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/
def ut (x y : SymTerm) : SymTerm := .app2 (.fbin .add {} .bf16) x y

/-- The value stored for 32-bit input pairs `c` (of `a`) and `d` (of `b`). -/
def vt (c d : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .add {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))

instance_of binop_bf16_every_element ut vt

end Sol.EwAdd
