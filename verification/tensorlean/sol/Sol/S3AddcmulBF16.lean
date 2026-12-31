import Sol.T16STheorem
import Sol.Instance

/-! The bf16 `addcmul` elementwise kernel compiled for three inputs that all have any row stride (vector width 8) is
correct for every launch shape meeting `T16SLaunch`, as an instance of `Sol.T16S.ternss_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.S3AddcmulBF16
open Sol.T16S
open Sol.T16 (TCongr)

def body : Stmt := stmt_of% (include_str "addcmul_bf16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of `e`), 16-bit cells. -/
def ut (x y z : SymTerm) : SymTerm := .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app3 (.ffmaMix {} .f32 .bf16) y z (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x))

/-- The value stored in a 32-bit cell for input elements `x0`, `y0`, `z0` (low half) and `x1`, `y1`, `z1`
(high half) of `a`, `b` and `e`. -/
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.cvtPack .bf16x2) (.app3 (.ffmaMix {} .f32 .bf16) y1 z1 (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x1)) (.app3 (.ffmaMix {} .f32 .bf16) y0 z0 (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x0))

instance_of ternss_b16_every_element ut ht

end Sol.S3AddcmulBF16
