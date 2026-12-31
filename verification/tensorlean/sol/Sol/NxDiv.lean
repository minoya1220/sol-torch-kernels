import Sol.B16NTheorem
import Sol.Instance

/-! The bf16 `div` elementwise kernel compiled for a strided first input and a contiguous second input is correct for
every launch shape meeting `B16NLaunch`, as an instance of `Sol.B16N.binn_b16_every_element`. In `B16NLaunch` and
below, `a`, `sa` are the contiguous (second) input's pointer and row stride and `b`, `sb`, `ssb` the strided (first)
input's. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.NxDiv
open Sol.B16N
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "div_bf16_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (the second, contiguous input) and `y` (the first, strided
input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))

/-- The value stored in a 32-bit output cell: `x` is the second (contiguous) input's 32-bit cell (two
elements), `y` and `z` the first (strided) input's elements behind the low and the high half. -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) x))) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) x)))

instance_of binn_b16_every_element bt vt

end Sol.NxDiv
