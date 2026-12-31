import Sol.VarTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row variance proof (fails by design)

Two broken copies of the `var` kernel. Each theorem below is a check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodyUpd` multiplies
instead of dividing in one Welford update (line 182: `m + d * n` for `m + d / n`), so `calib_upd`
(the per-lane states match `specP` on all 256 threads) is false. `bodyCorr` adds the
correction instead of subtracting it (line 373), so `calib_corr` (the output's term) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.VarCalib

open Sol.Var Sol.VarTpl
open Sol.RowSum (foldC3)

def bodyUpd : Stmt := stmt_of% (mutate (include_str "red128_var.ptx") 182 "div.rn.f32" "mul.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def bodyCorr : Stmt := stmt_of% (mutate (include_str "red128_var.ptx") 373 "sub.f32" "add.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], []⟩ b).map (·.2.stgs)).getD []

def ownOf (b : Stmt) (x : Nat) : SymTerm :=
  match findOwn (.warpValue x 1 0) (stgsOf b) with | some (_, T) => T | none => .unknown

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

def outOk (b : Stmt) : Bool :=
  match Sol.pathExecL 4 (DCOf b) block Sol.VarProbe.ps rmR (decC 0) initPureRegs0 b with
  | some r => r.writes.length == 1 && r.writes.all fun w => symTermEq w.val (Sol.fill (fun i =>
      if i < 3 then ownOf b (316 + i) else if i < 6 then vars 316 (i - 3) else .unknown) outT)
  | none => false

def specOk (b : Stmt) : Bool := (List.range 256).all fun j => (List.range 3).all fun k =>
  Sol.AddConc.teq (foldC3 (ceT j) (ownOf b (220 + k))) (specP j k)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_upd : specOk bodyUpd = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_corr : outOk bodyCorr = true := by decide +kernel

end Sol.VarCalib
