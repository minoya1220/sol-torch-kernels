import Sol.T16STheorem
import Sol.Instance

/-! The bf16 `clamp` elementwise kernel compiled for three inputs that all have any row stride (vector width 8) is
correct for every launch shape meeting `T16SLaunch`, as an instance of `Sol.T16S.ternss_b16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.S3ClampBF16
open Sol.T16S
open Sol.T16 (TCongr)

def body : Stmt := stmt_of% (include_str "clamp_bf16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of `e`), 16-bit cells. -/
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)))

/-- The value stored in a 32-bit cell for input elements `x0`, `y0`, `z0` (low half) and `x1`, `y1`, `z1`
(high half) of `a`, `b` and `e`. -/
def ht (x0 y0 z0 x1 y1 z1 : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z0 z0) z0 (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y0 y0) y0 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 y0) y0 x0)) z0) z0 (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y0 y0) y0 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x0 y0) y0 x0)))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) z1 z1) z1 (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y1 y1) y1 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 y1) y1 x1)) z1) z1 (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y1 y1) y1 (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x1 y1) y1 x1))))

instance_of ternss_b16_every_element ut ht

end Sol.S3ClampBF16
