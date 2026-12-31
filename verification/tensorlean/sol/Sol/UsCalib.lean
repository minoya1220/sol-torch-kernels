import Sol.UsNegF32
import Sol.UsAbsF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the strided one-input fp32 proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the neg kernel (the second vector lane reads one element past its strided
address; the second tail element is stored one element too far) and on the abs kernel paired with
neg's value function. Every `theorem` below must fail to build. -/
namespace Sol.UsCalib

def negLane : Stmt := stmt_of% (mutate (include_str "neg_f32_s.ptx") 82 "%r29, [%rd42]" "%r29, [%rd42+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def negTail : Stmt := stmt_of% (mutate (include_str "neg_f32_s.ptx") 122 "[%rd5+4], %r23" "[%rd5+8], %r23") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

#eval F32.checkRun (F32S.runWith Sol.UsNegF32.body F32S.vecTbl) (F32S.N.vecW Sol.UsNegF32.ut) F32S.N.vecR F32S.N.vecB F32S.N.vecG
#eval F32.checkRun (F32S.runWith negLane F32S.vecTbl) (F32S.N.vecW Sol.UsNegF32.ut) F32S.N.vecR F32S.N.vecB F32S.N.vecG
#eval F32.checkRun (F32S.runWith negTail (F32S.tailTbl 2)) ((F32S.N.tailW Sol.UsNegF32.ut).take 2) (F32S.N.tailR.take 2) [] []
#eval F32.checkRun (F32S.runWith Sol.UsAbsF32.body F32S.vecTbl) (F32S.N.vecW Sol.UsNegF32.ut) F32S.N.vecR F32S.N.vecB F32S.N.vecG

theorem neg_lane : F32.checkRun (F32S.runWith negLane F32S.vecTbl) (F32S.N.vecW Sol.UsNegF32.ut) F32S.N.vecR F32S.N.vecB F32S.N.vecG = true := by
  decide
theorem neg_tail : F32.checkRun (F32S.runWith negTail (F32S.tailTbl 2)) ((F32S.N.tailW Sol.UsNegF32.ut).take 2) (F32S.N.tailR.take 2) [] [] = true := by
  decide
theorem abs_as_neg : F32.checkRun (F32S.runWith Sol.UsAbsF32.body F32S.vecTbl) (F32S.N.vecW Sol.UsNegF32.ut) F32S.N.vecR F32S.N.vecB F32S.N.vecG = true := by
  decide
end Sol.UsCalib
