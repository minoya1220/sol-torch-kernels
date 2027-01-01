import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 comparison kernels (eq, ne, lt, le, gt, ge; vector width 4, bool output), structured
from PTX. -/
namespace Sol.CmpBody
def eq : Stmt := stmt% (include_str "cmp_eq_f32.ptx")
def ne : Stmt := stmt% (include_str "cmp_ne_f32.ptx")
def lt : Stmt := stmt% (include_str "cmp_lt_f32.ptx")
def le : Stmt := stmt% (include_str "cmp_le_f32.ptx")
def gt : Stmt := stmt% (include_str "cmp_gt_f32.ptx")
def ge : Stmt := stmt% (include_str "cmp_ge_f32.ptx")
end Sol.CmpBody
