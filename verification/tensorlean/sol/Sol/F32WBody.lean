import Sol.Ptx
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 `where` elementwise kernel (a bool condition and two fp32 inputs, vector width 4),
structured from PTX by the TensorLean fork's frontend. -/
namespace Sol.F32WBody
def whr : Stmt := stmt% (include_str "where_f32.ptx")
end Sol.F32WBody
