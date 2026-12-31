import Sol.V1HUTheorem
import Sol.Instance

/-! The bf16 `trunc` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1HU.v1u_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1Trunc
open Sol.V1HU
open Sol.UnSym (UCongr)

def body : Stmt := stmt_of% (include_str "trunc_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for input element `x`, 16-bit cell. -/
def u (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) x

instance_of v1u_b16_every_element u

end Sol.W1Trunc
