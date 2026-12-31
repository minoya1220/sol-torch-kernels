import Sol.T16XTheoremCSC
import Sol.Instance

/-! The bf16 `lerp` elementwise kernel with mixed strides (input 1 contiguous, input 2 strided, input 3 contiguous) is
correct for every launch shape meeting `T16XLaunch`, as an instance of `Sol.T16XCSC.ternx_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.XLerpBF16CSC
open Sol.T16XCSC
open Sol.T16 (TCongr)
open Sol.T16S (HCongr)

def body : Stmt := stmt_of% (include_str "lerp_bf16_csc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored in a tail element for input elements `x`, `y`, `z` (first, second, third input). -/
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z)) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) z))))))

/-- The value stored in a 32-bit full-window cell for its six operands (a strided input's two elements,
a contiguous input's 32-bit cell in both of its places, low half used in the first). -/
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) z1))) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) x1)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) z1)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) x1))) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y1 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) x1)))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.hi PackTy.b32) z1))))))) (.app3 .selp (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) z0))) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) x0)))) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) z0)) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) x0))) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app2 (.fbin .mul {} .f32) (.app3 (.ffmaMix {} .f32 .bf16) y0 (.const 16256) (.app1 (.fun1 .neg {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) x0)))) (.app2 (.fbin .sub {} .f32) (.const 1065353216) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) (.app1 (.lo PackTy.b32) z0)))))))

instance_of ternx_b16_every_element ut ht

end Sol.XLerpBF16CSC
