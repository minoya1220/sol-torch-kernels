import Sol.T16WPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the bf16 and fp16 `where` proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the bf16 kernel (the fp16 kernel's PTX is the same but for its name): a full
window taking element 7's condition from byte 6, a full window choosing the inputs the other way round for
one element, a tail element reading the next condition byte, a tail element choosing the inputs the other
way round. Every `theorem` below must fail to build. -/
namespace Sol.T16WCalib
open Sol.T16W Sol.T16W.N

def mutByte : Stmt := stmt_of% (include_str "where_bf16_mut_byte.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutSwap : Stmt := stmt_of% (include_str "where_bf16_mut_swap.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutTail : Stmt := stmt_of% (include_str "where_bf16_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutChoice : Stmt := stmt_of% (include_str "where_bf16_mut_choice.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (runWith Sol.T16WBody.whrB vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runWith mutByte vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runWith mutSwap vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runWith mutTail (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1)
#eval F32.checkRun (runWith mutChoice (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1)

set_option maxRecDepth 100000 in
theorem byte_vec : F32.checkRun (runWith mutByte vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem swap_vec : F32.checkRun (runWith mutSwap vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem tail_byte : F32.checkRun (runWith mutTail (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_choice : F32.checkRun (runWith mutChoice (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  decide
end Sol.T16WCalib
