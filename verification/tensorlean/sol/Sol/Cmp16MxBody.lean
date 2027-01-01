import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 comparison kernels (eq, ne, lt, le, gt, ge; vector width 8, bool output),
structured from PTX. -/
namespace Sol.Cmp16MxBody
def eq : Stmt := stmt% (include_str "cmp_eq_bf16_cs.ptx")
def ne : Stmt := stmt% (include_str "cmp_ne_bf16_cs.ptx")
def lt : Stmt := stmt% (include_str "cmp_lt_bf16_cs.ptx")
def le : Stmt := stmt% (include_str "cmp_le_bf16_cs.ptx")
def gt : Stmt := stmt% (include_str "cmp_gt_bf16_cs.ptx")
def ge : Stmt := stmt% (include_str "cmp_ge_bf16_cs.ptx")
def eqF16 : Stmt := stmt% (include_str "cmp_eq_f16_cs.ptx")
def neF16 : Stmt := stmt% (include_str "cmp_ne_f16_cs.ptx")
def ltF16 : Stmt := stmt% (include_str "cmp_lt_f16_cs.ptx")
def leF16 : Stmt := stmt% (include_str "cmp_le_f16_cs.ptx")
def gtF16 : Stmt := stmt% (include_str "cmp_gt_f16_cs.ptx")
def geF16 : Stmt := stmt% (include_str "cmp_ge_f16_cs.ptx")
end Sol.Cmp16MxBody
