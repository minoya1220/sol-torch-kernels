import Sol.F32WPaths
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 `where` proof: the per-kernel checks it rests on must fail on deliberately
wrong builds of the kernel (a full window taking element 3's condition from byte 2, a full window
choosing the inputs the other way round for element 0, a tail element reading the next condition byte,
a tail element choosing the inputs the other way round). Every `theorem` below must fail to build. -/
namespace Sol.F32WCalib
open Sol.F32W Sol.F32W.N

def runB (b : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (F32.mkDec tbl) initPureRegs0 b

def mutByte : Stmt := stmt_of% (mutate (include_str "where_f32.ptx") 104 "%r36, %r56, 0, 0x7773U" "%r36, %r56, 0, 0x7772U") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutSwap : Stmt := stmt_of% (mutate (include_str "where_f32.ptx") 143 "%r50, %r48, %r5, %p26" "%r50, %r5, %r48, %p26") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "where_f32.ptx") 165 "%rs5, [%rd10]" "%rs5, [%rd10+1]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutChoice : Stmt := stmt_of% (mutate (include_str "where_f32.ptx") 167 "%rd30, %rd12, %rd11, %p10" "%rd30, %rd11, %rd12, %p10") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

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
