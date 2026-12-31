import Sol.UnNeg
import Sol.UnAbs
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration of the one-input proof: the per-kernel checks it rests on must fail on deliberately
wrong builds of neg (one vector lane negates the wrong element; window offset shifted by 2 instead
of 3) and on the neg kernel paired with abs's value functions. -/
namespace Sol.UnSymCalib
open Sol.UnSym Sol.UnSym.N

def mutLane : Stmt := stmt_of% (mutate (include_str "neg_bf16.ptx") 97 "%rs27, %rs25" "%rs27, %rs26") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def mutWindow : Stmt := stmt_of% (mutate (include_str "neg_bf16.ptx") 60 "%r18, %r17, 3" "%r18, %r17, 2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

#eval AddSym.checkRun (runWith Sol.UnNeg.body vecTbl) (vecW Sol.UnNeg.ut Sol.UnNeg.vt) vecR vecB vecG
#eval AddSym.checkRun (runWith mutLane vecTbl) (vecW Sol.UnNeg.ut Sol.UnNeg.vt) vecR vecB vecG
#eval AddSym.checkRun (runWith mutWindow vecTbl) (vecW Sol.UnNeg.ut Sol.UnNeg.vt) vecR vecB vecG
#eval AddSym.checkRun (runWith Sol.UnNeg.body vecTbl) (vecW Sol.UnAbs.ut Sol.UnAbs.vt) vecR vecB vecG
#eval (List.range 8).map fun m => AddSym.checkRun (runWith mutWindow (tailTbl m))
  ((tail7W Sol.UnNeg.ut Sol.UnNeg.vt).take m) (tail7R.take m) [] []

-- The proof's vector-path step, attempted on the wrong inputs: these must fail.
set_option maxRecDepth 100000 in
theorem lane_vec : AddSym.checkRun (runWith mutLane vecTbl) (vecW Sol.UnNeg.ut Sol.UnNeg.vt) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : AddSym.checkRun (runWith mutWindow vecTbl) (vecW Sol.UnNeg.ut Sol.UnNeg.vt) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem neg_as_abs : AddSym.checkRun (runWith Sol.UnNeg.body vecTbl) (vecW Sol.UnAbs.ut Sol.UnAbs.vt) vecR vecB vecG = true := by
  decide
end Sol.UnSymCalib
