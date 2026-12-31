import Sol.StdTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row standard deviation proof (fails by design)

Two broken copies of the `std` kernel. Each theorem below is a check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodyUpd` multiplies
instead of dividing in one Welford update (line 182), so `calib_upd` (the per-lane states match
`specP` on all 256 threads) is false. `bodySqrt` drops the final square root (line 379,
`sqrt.rn.f32` becomes `mov.b32`), so `calib_sqrt` (the output's term) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend Sol.WarpEnv2

namespace Sol.StdCalib

open Sol.Std Sol.VarTpl
open Sol.Red128.Kernel (findOwn vars)
open Sol.RowSum (foldC3)

def bodyUpd : Stmt := stmt_of% (mutate (include_str "red128_std.ptx") 182 "div.rn.f32" "mul.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def bodySqrt : Stmt := stmt_of% (mutate (include_str "red128_std.ptx") 379 "sqrt.rn.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"

/-- The kernel with body `b`. -/
def KOf (b : Stmt) : Red128.Kernel := { K with body := b }

def ownOf (b : Stmt) (x : Nat) : SymTerm :=
  match findOwn (.warpValue x 1 0) (KOf b).stgs with | some (_, T) => T | none => .unknown

def outOk (b : Stmt) : Bool :=
  match (KOf b).run 0 with
  | some r => r.writes.length == 1 && r.writes.all fun w => Sol.AddConc.teq w.val (.app1 fsqrtF (Sol.fill (fun i =>
      if i < 3 then ownOf b (316 + i) else if i < 6 then vars 316 (i - 3) else .unknown) outT))
  | none => false

def specOk (b : Stmt) : Bool := (List.range 256).all fun j => (List.range 3).all fun k =>
  Sol.AddConc.teq (foldC3 (K.ceT j) (ownOf b (220 + k))) (specP j k)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_upd : specOk bodyUpd = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_sqrt : outOk bodySqrt = true := by decide +kernel

end Sol.StdCalib
