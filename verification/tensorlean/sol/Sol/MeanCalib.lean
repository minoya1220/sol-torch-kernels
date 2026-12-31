import Sol.MeanTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row mean proof (fails by design)

Two broken copies of the `mean` kernel. Each theorem below is the output-term check the proof relies
on, run on the broken kernel; each is false, so this module fails to build. `bodyMul`
replaces the final `mul.f32` by a `mov` (line 423: the sum is stored, not the mean), and
`bodyRcp` computes the reciprocal with `rcp.approx.f32` instead of `rcp.rn.f32` (line 422).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.MeanCalib

open Sol.Mean

def bodyMul : Stmt := stmt_of% (mutate (include_str "red128_mean.ptx") 423 "mul.f32 \t%r32, %r182, %r31" "mov.b32 \t%r32, %r31") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyRcp : Stmt := stmt_of% (mutate (include_str "red128_mean.ptx") 422 "rcp.rn.f32" "rcp.approx.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], none⟩ b).map (·.2.stgs)).getD []

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

/-- The run of lane class 0 writes once, the reciprocal of the count times the team's sum. -/
def outOk (b : Stmt) : Bool :=
  match Sol.pathExecD (DCOf b) block Sol.MeanProbe.ps rmR (decC 0) initPureRegs0 b with
  | some r => r.writes.length == 1 &&
      r.writes.all fun w => Sol.AddConc.teq w.val (.app2 fmulF (.app1 frcpF (.const countBits)) (Uk 2))
  | none => false

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_mul : outOk bodyMul = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_rcp : outOk bodyRcp = true := by decide +kernel

end Sol.MeanCalib
