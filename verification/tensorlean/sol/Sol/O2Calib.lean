import Sol.O2AddF32
import Sol.O2SubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof with two outer dimensions: the per-kernel checks it rests on
must fail on deliberately wrong builds of the add kernel (the first input's row start uses its second
outer stride in place of its first; the second tail element is stored one element too far) and on the
sub kernel paired with add's value function. Every `theorem` below must fail to build. -/
namespace Sol.O2Calib

def addStride : Stmt := stmt_of% (mutate (include_str "add_f32_o2.ptx") 68 "%r28, %r26, %r9, %r27" "%r28, %r26, %r10, %r27") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_f32_o2.ptx") 157 "[%rd10+4], %r40" "[%rd10+8], %r40") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

#eval F32.checkRun (F32O.runWith Sol.O2AddF32.body F32O.vecTbl) (F32O.N.vecW Sol.O2AddF32.ut) F32O.N.vecR F32O.N.vecB F32O.N.vecG
#eval F32.checkRun (F32O.runWith addStride F32O.vecTbl) (F32O.N.vecW Sol.O2AddF32.ut) F32O.N.vecR F32O.N.vecB F32O.N.vecG
#eval F32.checkRun (F32O.runWith addTail (F32O.tailTbl 2)) ((F32O.N.tailW Sol.O2AddF32.ut).take 2) (F32O.N.tailR.take 4) [] []
#eval F32.checkRun (F32O.runWith Sol.O2SubF32.body F32O.vecTbl) (F32O.N.vecW Sol.O2AddF32.ut) F32O.N.vecR F32O.N.vecB F32O.N.vecG

theorem add_stride : F32.checkRun (F32O.runWith addStride F32O.vecTbl) (F32O.N.vecW Sol.O2AddF32.ut) F32O.N.vecR F32O.N.vecB F32O.N.vecG = true := by
  decide
theorem add_tail : F32.checkRun (F32O.runWith addTail (F32O.tailTbl 2)) ((F32O.N.tailW Sol.O2AddF32.ut).take 2) (F32O.N.tailR.take 4) [] [] = true := by
  decide
theorem sub_as_add : F32.checkRun (F32O.runWith Sol.O2SubF32.body F32O.vecTbl) (F32O.N.vecW Sol.O2AddF32.ut) F32O.N.vecR F32O.N.vecB F32O.N.vecG = true := by
  decide
end Sol.O2Calib
