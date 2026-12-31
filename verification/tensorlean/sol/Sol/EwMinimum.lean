import Sol.AddSymTheorem
import Sol.Instance

/-! The bf16 `minimum` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.AddSym.binop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.EwMinimum
open Sol.AddSym

def body : Stmt := stmt_of% (include_str "minimum_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (of `a`) and `y` (of `b`), 16-bit cells. -/
def ut (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)

/-- The value stored for 32-bit input pairs `c` (of `a`) and `d` (of `b`). -/
def vt (c d : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) d) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app1 (.lo .b32) d) (.app1 (.lo .b32) c))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) d) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)) (.app1 (.hi .b32) d) (.app1 (.hi .b32) c)))

instance_of binop_bf16_every_element ut vt

end Sol.EwMinimum
