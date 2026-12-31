import Sol.UsBTheorem
import Sol.Instance

/-! The bf16 `floor` elementwise kernel compiled for an input with any row stride is correct for every launch shape
meeting `UsLaunch`, as an instance of `Sol.UsB.unops_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsFloor
open Sol.UsB
open Sol.UnSym (UCongr)
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "floor_bf16_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) x

/-- The value stored in a 32-bit output cell for input elements `x` (low half) and `y` (high half). -/
def pt (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rm) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) x) (.app1 (.cvtData (some .rm) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) y)

instance_of unops_b16_every_element ut pt

end Sol.UsFloor
