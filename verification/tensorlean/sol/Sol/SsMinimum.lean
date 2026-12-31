import Sol.UsBBTheorem
import Sol.Instance

/-! The bf16 `minimum` elementwise kernel compiled for two inputs that both have any row stride is correct for every
launch shape meeting `UsBBLaunch`, as an instance of `Sol.UsBB.binss_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.SsMinimum
open Sol.UsBB
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "minimum_bf16_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (first input) and `y` (second input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)

/-- The value stored in a 32-bit output cell: `x`, `y` are the low half's input elements (first and second
input), `z`, `w` the high half's. -/
def qt (x y z w : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) x y) y x)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) w w) w (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) z w) w z))

instance_of binss_b16_every_element bt qt

end Sol.SsMinimum
