import Sol.EwMaximum
import Sol.EwMinimum
import Sol.UnRelu
import Sol.UnLeakyRelu
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration of the 16-bit select kernels (TensorLean fork, 32-bit pack of two selects): the
per-kernel checks must fail on bf16 maximum with one vector-lane select's operands swapped, on the
bf16 maximum kernel paired with minimum's value functions, and on the bf16 relu kernel paired with
leaky_relu's. -/
namespace Sol.Sel16Calib

def mutSel : Stmt := stmt_of% (include_str "maximum_bf16_mut_sel.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000 in
theorem sel_vec : Sol.AddSym.checkRun (Sol.AddSym.runWith mutSel Sol.AddSym.vecTbl)
    (Sol.AddSym.N.vecW Sol.EwMaximum.ut Sol.EwMaximum.vt) Sol.AddSym.N.vecR Sol.AddSym.N.vecB Sol.AddSym.N.vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem max_as_min : Sol.AddSym.checkRun (Sol.AddSym.runWith Sol.EwMaximum.body Sol.AddSym.vecTbl)
    (Sol.AddSym.N.vecW Sol.EwMinimum.ut Sol.EwMinimum.vt) Sol.AddSym.N.vecR Sol.AddSym.N.vecB Sol.AddSym.N.vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem relu_as_leaky : Sol.AddSym.checkRun (Sol.UnSym.runWith Sol.UnRelu.body Sol.UnSym.vecTbl)
    (Sol.UnSym.N.vecW Sol.UnLeakyRelu.ut Sol.UnLeakyRelu.vt) Sol.UnSym.N.vecR Sol.UnSym.N.vecB Sol.UnSym.N.vecG = true := by
  decide

end Sol.Sel16Calib
