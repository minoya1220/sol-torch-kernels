import Sol.F32MTheorem
import Sol.Instance

/-! The fp32 `maximum` elementwise kernel compiled for a contiguous first input and a strided second input is correct
for every launch shape meeting `F32MLaunch`, as an instance of `Sol.F32M.binm_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.MxMaximumF32
open Sol.F32M
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "maximum_f32_cs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored in a tail window for input elements `x` (first input) and `y` (second input). -/
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

/-- The value stored in a full window for input elements `x` (first input, a half of a 64-bit word) and
`y` (second input). -/
def vt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

instance_of binm_f32_every_element bt vt

end Sol.MxMaximumF32
