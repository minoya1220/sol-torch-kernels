import Sol.F32WPaths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 `where` proof: the per-kernel checks it rests on must fail on deliberately
wrong builds of the kernel (a full window taking element 3's condition from byte 2, a full window
choosing the inputs the other way round for element 0, a tail element reading the next condition byte,
a tail element choosing the inputs the other way round). Every `theorem` below must fail to build. -/
namespace Sol.F32WCalib
open Sol.F32W Sol.F32W.N

def runB (b : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (F32.mkDec tbl) initPureRegs0 b

def mutByte : Stmt := stmt_of% (include_str "where_f32_mut_byte.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutSwap : Stmt := stmt_of% (include_str "where_f32_mut_swap.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutTail : Stmt := stmt_of% (include_str "where_f32_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutChoice : Stmt := stmt_of% (include_str "where_f32_mut_choice.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (runB bd vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runB mutByte vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runB mutSwap vecTbl) vecW vecR vecB vecG
#eval F32.checkRun (runB mutTail (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1)
#eval F32.checkRun (runB mutChoice (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1)

set_option maxRecDepth 100000 in
theorem byte_vec : F32.checkRun (runB mutByte vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem swap_vec : F32.checkRun (runB mutSwap vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem tail_byte : F32.checkRun (runB mutTail (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_choice : F32.checkRun (runB mutChoice (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  decide
end Sol.F32WCalib
