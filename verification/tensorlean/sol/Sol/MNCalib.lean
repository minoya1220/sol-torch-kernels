import Sol.MNTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row minimum-with-index proof (fails by design)

Three broken copies of the kernel. Each theorem below is the check `Sol.MN.lets_ok` (every named
value of the run is the merge of the right states at all 256 lanes), run on a broken kernel; each
is false, so this module fails to build. `bodyIlt` compares the indices with `setp.gt.s32`
instead of `setp.lt.s32` in the first warp butterfly (line 304), so ties go to the larger index.
`bodyFlt` compares the values with `setp.gt.f32` instead of `setp.lt.f32` in slot 0's
step (line 188). `bodySel` swaps the index `selp`'s operands in the first warp butterfly
(line 314), so the index no longer follows the value.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.MNCalib

open Sol.MN
open Sol.RowSum (foldC3)

def bodyIlt : Stmt := stmt_of% (mutate (include_str "red128_min.ptx") 304 "setp.lt.s32" "setp.gt.s32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def bodyFlt : Stmt := stmt_of% (mutate (include_str "red128_min.ptx") 188 "setp.lt.f32" "setp.gt.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"
def bodySel : Stmt := stmt_of% (mutate (include_str "red128_min.ptx") 314 "%r77, %r75, %r73, %p123" "%r77, %r73, %r75, %p123") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_Int_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], []⟩ b).map (·.2.stgs)).getD []

def ownHasOf (st : List Stg) (j : Nat) (v : Var) (X : SymTerm) : Bool :=
  match findOwn v st with
  | some (act, T) => act j && Sol.AddConc.teq (foldC3 (ceT j) T) X
  | none => false

def letsOkOf (b : Stmt) : Bool :=
  let st := stgsOf b
  (List.range 256).all fun j => specVars.all fun v => ownHasOf st j v (expT j v)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_ilt : letsOkOf bodyIlt = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_flt : letsOkOf bodyFlt = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_sel : letsOkOf bodySel = true := by decide +kernel

end Sol.MNCalib
