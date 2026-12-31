import Sol.F32S3Theorem
import Sol.Instance

/-! The fp32 `addcdiv` elementwise kernel compiled for three inputs that all have any row stride is correct for every
launch shape meeting `F32S3Launch`, as an instance of `Sol.F32S3.ternss_f32_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.S3AddcdivF32
open Sol.F32S3
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "addcdiv_f32_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x`, `y` and `z` (first, second and third input), all 32-bit. -/
def tt (x y z : SymTerm) : SymTerm := .app2 (.fbin .add {} .f32) x (.app2 (.fbin .div {} .f32) y z)

instance_of ternss_f32_every_element tt

end Sol.S3AddcdivF32
