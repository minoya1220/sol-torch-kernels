import Sol.V1HTTheorem
import Sol.Instance

/-! The bf16 `lerp` elementwise kernel compiled with vector width 1 is correct for every launch shape meeting the
preconditions, as an instance of `Sol.V1HT.v1t_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.W1Lerp
open Sol.V1HT
open Sol.F32T (TCongr)

def body : Stmt := stmt_of% (include_str "lerp_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of the third input), 16-bit cells. -/
def u (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z))))))

instance_of v1t_b16_every_element u

end Sol.W1Lerp
