import Sol.B16NTheorem
import Sol.Instance

/-! The bf16 `mul` elementwise kernel compiled for a strided first input and a contiguous second input is correct for
every launch shape meeting `B16NLaunch`, as an instance of `Sol.B16N.binn_b16_every_element`. In `B16NLaunch` and
below, `a`, `sa` are the contiguous (second) input's pointer and row stride and `b`, `sb`, `ssb` the strided (first)
input's. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.NxMul
open Sol.B16N
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "mul_bf16_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (the second, contiguous input) and `y` (the first, strided
input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .mul {} .bf16) y x

/-- The value stored in a 32-bit output cell: `x` is the second (contiguous) input's 32-bit cell (two
elements), `y` and `z` the first (strided) input's elements behind the low and the high half. -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.pack .b32) (.app2 (.fbin .mul {} .bf16) y (.app1 (.lo .b32) x)) (.app2 (.fbin .mul {} .bf16) z (.app1 (.hi .b32) x))

instance_of binn_b16_every_element bt vt

end Sol.NxMul
