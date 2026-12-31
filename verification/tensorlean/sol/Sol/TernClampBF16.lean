import Sol.T16Theorem
import Sol.Instance

/-! The bf16 `clamp` elementwise kernel (vector width 8, inputs contiguous along the row) is correct for every aligned
launch shape, as an instance of `Sol.T16.ternop16_every_element`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend

namespace Sol.TernClampBF16
open Sol.T16

def body : Stmt := stmt_of% (include_str "clamp_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

/-- The value stored for input elements `x` (of `a`), `y` (of `b`) and `z` (of `e`), 16-bit cells. -/
def ut (x y z : SymTerm) : SymTerm := .app3 .selp (.app2 (.fsetp .nan true .bf16 false) z z) z (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)) z) z (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) y y) y (.app3 .selp (.app2 (.fsetp .le false .bf16 false) x y) y x)))

/-- The value stored for 32-bit input pairs `x` (of `a`), `y` (of `b`) and `z` (of `e`). -/
def vt (x y z : SymTerm) : SymTerm := .app2 (.packD .b32) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) z) (.app1 (.lo .b32) z)) (.app1 (.lo .b32) z) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) y) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app1 (.lo .b32) x))) (.app1 (.lo .b32) z)) (.app1 (.lo .b32) z) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.lo .b32) y) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.lo .b32) x) (.app1 (.lo .b32) y)) (.app1 (.lo .b32) y) (.app1 (.lo .b32) x))))) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) z) (.app1 (.hi .b32) z)) (.app1 (.hi .b32) z) (.app3 .selp (.app2 (.fsetp .ge false .bf16 false) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) y) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app1 (.hi .b32) x))) (.app1 (.hi .b32) z)) (.app1 (.hi .b32) z) (.app3 .selp (.app2 (.fsetp .nan true .bf16 false) (.app1 (.hi .b32) y) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app3 .selp (.app2 (.fsetp .le false .bf16 false) (.app1 (.hi .b32) x) (.app1 (.hi .b32) y)) (.app1 (.hi .b32) y) (.app1 (.hi .b32) x)))))

instance_of ternop16_every_element ut vt

end Sol.TernClampBF16
