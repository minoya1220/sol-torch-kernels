import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 comparison kernels (eq, ne, lt, le, gt, ge; vector width 8, bool output), second input broadcast along the row,
structured from PTX. -/
namespace Sol.Cmp16BBody
def eq : Stmt := stmt% (include_str "cmp_eq_bf16_bc10.ptx")
def ne : Stmt := stmt% (include_str "cmp_ne_bf16_bc10.ptx")
def lt : Stmt := stmt% (include_str "cmp_lt_bf16_bc10.ptx")
def le : Stmt := stmt% (include_str "cmp_le_bf16_bc10.ptx")
def gt : Stmt := stmt% (include_str "cmp_gt_bf16_bc10.ptx")
def ge : Stmt := stmt% (include_str "cmp_ge_bf16_bc10.ptx")
def eqF16 : Stmt := stmt% (include_str "cmp_eq_f16_bc10.ptx")
def neF16 : Stmt := stmt% (include_str "cmp_ne_f16_bc10.ptx")
def ltF16 : Stmt := stmt% (include_str "cmp_lt_f16_bc10.ptx")
def leF16 : Stmt := stmt% (include_str "cmp_le_f16_bc10.ptx")
def gtF16 : Stmt := stmt% (include_str "cmp_gt_f16_bc10.ptx")
def geF16 : Stmt := stmt% (include_str "cmp_ge_f16_bc10.ptx")
end Sol.Cmp16BBody
