import Sol.UnSymTheorem
import Sol.Instance

/-! The bf16 `trunc` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.UnSym.unop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnTrunc
open Sol.UnSym

def body : Stmt := stmt_of% (include_str "trunc_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) x

/-- The value stored for a 32-bit input pair `c`. -/
def vt (c : SymTerm) : SymTerm := .app2 (.pack .b32) (.app1 (.cvtData (some .rz) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) (.app1 (.lo .b32) c)) (.app1 (.cvtData (some .rz) {} (CTy.flt .bf16) (CTy.flt .bf16) .w16 .w16) (.app1 (.hi .b32) c))

instance_of unop_bf16_every_element ut vt

end Sol.UnTrunc
