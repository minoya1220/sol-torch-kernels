import Sol.T16XTheoremSCC
import Sol.Instance

/-! The bf16 `clamp` elementwise kernel with mixed strides (input 1 strided, input 2 contiguous, input 3 contiguous)
is correct for every launch shape meeting `T16XLaunch`, as an instance of `Sol.T16XSCC.ternx_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.XClampBF16SCC
open Sol.T16XSCC
open Sol.T16 (TCongr)
open Sol.T16S (HCongr)

def body : Stmt := stmt_of% (include_str "clamp_bf16_scc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored in a tail element for input elements `x`, `y`, `z` (first, second, third input). -/
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)))

/-- The value stored in a 32-bit full-window cell for its six operands (a strided input's two elements,
a contiguous input's 32-bit cell in both of its places, low half used in the first). -/
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo PackTy.b32) z0) (.app1 (.lo PackTy.b32) z0)) (.app1 (.lo PackTy.b32) z0) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo PackTy.b32) y0) (.app1 (.lo PackTy.b32) y0)) (.app1 (.lo PackTy.b32) y0) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 (.app1 (.lo PackTy.b32) y0)) (.app1 (.lo PackTy.b32) y0) x0)) (.app1 (.lo PackTy.b32) z0)) (.app1 (.lo PackTy.b32) z0) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo PackTy.b32) y0) (.app1 (.lo PackTy.b32) y0)) (.app1 (.lo PackTy.b32) y0) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 (.app1 (.lo PackTy.b32) y0)) (.app1 (.lo PackTy.b32) y0) x0)))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi PackTy.b32) z1) (.app1 (.hi PackTy.b32) z1)) (.app1 (.hi PackTy.b32) z1) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi PackTy.b32) y1) (.app1 (.hi PackTy.b32) y1)) (.app1 (.hi PackTy.b32) y1) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 (.app1 (.hi PackTy.b32) y1)) (.app1 (.hi PackTy.b32) y1) x1)) (.app1 (.hi PackTy.b32) z1)) (.app1 (.hi PackTy.b32) z1) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi PackTy.b32) y1) (.app1 (.hi PackTy.b32) y1)) (.app1 (.hi PackTy.b32) y1) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 (.app1 (.hi PackTy.b32) y1)) (.app1 (.hi PackTy.b32) y1) x1))))

instance_of ternx_b16_every_element ut ht

end Sol.XClampBF16SCC
