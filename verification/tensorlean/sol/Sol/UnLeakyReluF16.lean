import Sol.UnSymTheorem
import Sol.Instance

/-! The f16 `leaky_relu` elementwise kernel is correct for every aligned launch shape, as an instance of
`Sol.UnSym.unop_bf16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UnLeakyReluF16
open Sol.UnSym

def body : Stmt := stmt_of% (include_str "leaky_relu_f16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .f16 false) x (.const 0)) x (.app1 (.cvtData none {} (CTy.flt .f16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) x) (.const 1008981770)))

/-- The value stored for a 32-bit input pair `c`. -/
def vt (c : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) (.app1 (.lo .b32) c) (.const 0)) (.app1 (.lo .b32) c) (.app1 (.cvtData none {} (CTy.flt .f16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) (.app1 (.lo .b32) c)) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .f16 false) (.app1 (.hi .b32) c) (.const 0)) (.app1 (.hi .b32) c) (.app1 (.cvtData none {} (CTy.flt .f16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .f16) .w32 .w16) (.app1 (.hi .b32) c)) (.const 1008981770))))

instance_of unop_bf16_every_element ut vt

end Sol.UnLeakyReluF16
