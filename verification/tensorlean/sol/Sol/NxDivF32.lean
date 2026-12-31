import Sol.F32NTheorem
import Sol.Instance

/-! The fp32 `div` elementwise kernel compiled for a contiguous first input and a strided second input is correct for
every launch shape meeting `F32NLaunch`, as an instance of `Sol.F32N.binn_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.NxDivF32
open Sol.F32N
open Sol.F32 (BCongr)

def body : Stmt := stmt_of% (include_str "div_f32_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

/-- The value stored in a tail window for input elements `x` (the second, contiguous input) and `y` (the
first, strided input). -/
def bt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x

/-- The value stored in a full window for input elements `x` (the second, contiguous input, a half of a
64-bit word) and `y` (the first, strided input). -/
def vt (x y : SymTerm) : SymTerm := .app2 (.fbin .div {} .f32) y x

instance_of binn_f32_every_element bt vt

end Sol.NxDivF32
