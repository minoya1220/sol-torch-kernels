import Sol.T16Theorem
import Sol.Instance

/-! The bf16 `addcdiv` elementwise kernel (vector width 8, inputs contiguous along the row) is correct for every
aligned launch shape, as an instance of `Sol.T16.ternop16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.TernAddcdivBF16
open Sol.T16

def body : Stmt := stmt_of% (include_str "addcdiv_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of `e`), 16-bit cells. -/
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) x (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z)))

/-- The value stored for 32-bit input pairs `x` (of `a`), `y` (of `b`) and `z` (of `e`). -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 (.ffmaMix {} .f32 .bf16) (.app1 (.hi .b32) x) (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) y)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi .b32) z)))) (.app3 (.ffmaMix {} .f32 .bf16) (.app1 (.lo .b32) x) (.const 16256) (.app2 (.fbin .div {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) y)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo .b32) z))))

instance_of ternop16_every_element ut vt

end Sol.TernAddcdivBF16
