import Sol.UsBBTheorem
import Sol.Instance

/-! The bf16 `div` elementwise kernel compiled for two inputs that both have any row stride is correct for every
launch shape meeting `UsBBLaunch`, as an instance of `Sol.UsBB.binss_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.SsDiv
open Sol.UsBB
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "div_bf16_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (first input) and `y` (second input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

/-- The value stored in a 32-bit output cell: `x`, `y` are the low half's input elements (first and second
input), `z`, `w` the high half's. -/
def qt (x y z w : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) w)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

instance_of binss_b16_every_element bt qt

end Sol.SsDiv
