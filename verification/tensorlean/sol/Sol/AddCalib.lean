import Sol.AddConc
import Reconstruct.StmtElab
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration: the same check on two deliberately wrong builds must fail. -/
namespace Sol.AddCalib
open Sol.AddConc

def mutLane : Stmt := stmt_of% (mutate (include_str "add_bf16.ptx") 135 "%rs60, %rs3, %rs58" "%rs60, %rs4, %rs58") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutWindow : Stmt := stmt_of% (mutate (include_str "add_bf16.ptx") 67 "%r20, %r19, 3" "%r20, %r19, 2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

def checkWith (body : Stmt) (n : Nat) : Bool :=
  match pathExec block ps (concTerm (ce n)) dec initPureRegs0 body with
  | none => false
  | some r => wsEq r.writes (specWrites n) && r.reads.all readOk &&
      r.stvBases.all stvOk && r.iteGuards.isEmpty

#eval (List.range 256).filter (fun n => !checkWith Sol.AddBf16.body n)
#eval (List.range 256).filter (fun n => !checkWith mutLane n)
#eval (List.range 256).filter (fun n => !checkWith mutWindow n)

-- The proof's key step, attempted on the wrong builds: these must fail.
set_option maxRecDepth 100000 in
theorem lane_thread0 : checkWith mutLane 0 = true := by decide
set_option maxRecDepth 100000 in
theorem window_thread1 : checkWith mutWindow 1 = true := by decide
end Sol.AddCalib
