import Sol.UnSymTheorem
import Sol.Instance

/-! The f16 `relu` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.UnSym.unop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnReluF16
open Sol.UnSym

def body : Stmt := stmt_of% (include_str "relu_f16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .le false .f16 false) x (.const 0)) (.const 0) x

/-- The value stored for a 32-bit input pair `c`. -/
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.lo .b32) c) (.const 0)) (.const 0) (.app1 (.lo .b32) c)) (.app3 .selp (.app2 (.fsetp .le false .f16 false) (.app1 (.hi .b32) c) (.const 0)) (.const 0) (.app1 (.hi .b32) c))

instance_of unop_bf16_every_element ut vt

end Sol.UnReluF16
