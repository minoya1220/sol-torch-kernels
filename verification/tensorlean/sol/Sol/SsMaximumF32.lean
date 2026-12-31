import Sol.F32SSTheorem
import Sol.Instance

/-! The fp32 `maximum` elementwise kernel compiled for two inputs that both have any row stride is correct for every
launch shape meeting `F32SSLaunch`, as an instance of `Sol.F32SS.binss_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.SsMaximumF32
open Sol.F32SS
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "maximum_f32_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored for input elements `x` (first input) and `y` (second input), both 32-bit. -/
def bt (x y : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .f32 false) x y) y x)

instance_of binss_f32_every_element bt

end Sol.SsMaximumF32
