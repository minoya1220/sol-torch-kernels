import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 comparison kernels (eq, ne, lt, le, gt, ge; vector width 4, bool output), second input broadcast along the row, structured from PTX. -/
namespace Sol.CmpBBody
def eq : Stmt := stmt% (include_str "cmp_eq_f32_bc10.ptx")
def ne : Stmt := stmt% (include_str "cmp_ne_f32_bc10.ptx")
def lt : Stmt := stmt% (include_str "cmp_lt_f32_bc10.ptx")
def le : Stmt := stmt% (include_str "cmp_le_f32_bc10.ptx")
def gt : Stmt := stmt% (include_str "cmp_gt_f32_bc10.ptx")
def ge : Stmt := stmt% (include_str "cmp_ge_f32_bc10.ptx")
end Sol.CmpBBody
