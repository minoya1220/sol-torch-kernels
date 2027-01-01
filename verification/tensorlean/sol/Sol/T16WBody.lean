import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 `where` elementwise kernels (a bool condition and two 16-bit inputs, vector width
8), structured from PTX by the TensorLean fork's frontend. -/
namespace Sol.T16WBody
def whrB : Stmt := stmt% (include_str "where_bf16.ptx")
def whrH : Stmt := stmt% (include_str "where_f16.ptx")
end Sol.T16WBody
