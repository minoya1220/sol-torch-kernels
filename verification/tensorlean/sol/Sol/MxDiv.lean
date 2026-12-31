import Sol.B16MTheorem
import Sol.Instance

/-! The bf16 `div` elementwise kernel compiled for a contiguous first input and a strided second input is correct for
every launch shape meeting `B16MLaunch`, as an instance of `Sol.B16M.binm_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.MxDiv
open Sol.B16M
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "div_bf16_cs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (first input) and `y` (second input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

/-- The value stored in a 32-bit output cell: `x` is the first input's 32-bit cell (two elements), `y`
and `z` the second input's elements behind the low and the high half. -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z)) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y))

instance_of binm_b16_every_element bt vt

end Sol.MxDiv
