import Sol.B16NTheorem
import Sol.Instance

/-! The bf16 `maximum` elementwise kernel compiled for a strided first input and a contiguous second input is correct
for every launch shape meeting `B16NLaunch`, as an instance of `Sol.B16N.binn_b16_every_element`. In `B16NLaunch` and
below, `a`, `sa` are the contiguous (second) input's pointer and row stride and `b`, `sb`, `ssb` the strided (first)
input's. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.NxMaximum
open Sol.B16N
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "maximum_bf16_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (the second, contiguous input) and `y` (the first, strided
input), both 16-bit cells. -/
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) x x) x (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y x) x y)

/-- The value stored in a 32-bit output cell: `x` is the second (contiguous) input's 32-bit cell (two
elements), `y` and `z` the first (strided) input's elements behind the low and the high half. -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) y (.app1 (.lo .b32) x)) (.app1 (.lo .b32) x) y)) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) z (.app1 (.hi .b32) x)) (.app1 (.hi .b32) x) z))

instance_of binn_b16_every_element bt vt

end Sol.NxMaximum
