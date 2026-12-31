import Sol.UsBTheorem
import Sol.Instance

/-! The bf16 `leaky_relu` elementwise kernel compiled for an input with any row stride is correct for every launch
shape meeting `UsLaunch`, as an instance of `Sol.UsB.unops_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.UsLeakyRelu
open Sol.UsB
open Sol.UnSym (UCongr)
open Sol.AddSym (BCongr)

def body : Stmt := stmt_of% (include_str "leaky_relu_bf16_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

/-- The value stored for one input element `x` (a 16-bit cell). -/
def ut (x : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1008981770)))

/-- The value stored in a 32-bit output cell for input elements `x` (low half) and `y` (high half). -/
def pt (x y : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) x (.const 0)) x (.app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x) (.const 1008981770)))) (.app3 .selp (.app2 (.fsetp .gt false .bf16 false) y (.const 0)) y (.app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app2 (.fbin .mul {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.const 1008981770))))

instance_of unops_b16_every_element ut pt

end Sol.UsLeakyRelu
