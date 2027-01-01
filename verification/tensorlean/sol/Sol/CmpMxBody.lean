import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 comparison kernels (eq, ne, lt, le, gt, ge; vector width 4, bool output), both inputs strided, structured from PTX. -/
namespace Sol.CmpMxBody
def eq : Stmt := stmt% (include_str "cmp_eq_f32_cs.ptx")
def ne : Stmt := stmt% (include_str "cmp_ne_f32_cs.ptx")
def lt : Stmt := stmt% (include_str "cmp_lt_f32_cs.ptx")
def le : Stmt := stmt% (include_str "cmp_le_f32_cs.ptx")
def gt : Stmt := stmt% (include_str "cmp_gt_f32_cs.ptx")
def ge : Stmt := stmt% (include_str "cmp_ge_f32_cs.ptx")
end Sol.CmpMxBody
