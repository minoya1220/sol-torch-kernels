import Sol.RowSum2Tree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row-sum proof (fails by design)

Two broken copies of the 128-lane row-sum kernel. Each theorem below is a check the proof relies on,
run on the broken kernel; each is false, so this module fails to build. `bodyLd`
changes the shared load's address mask from 12 to 8, so lanes load the wrong warps' sums
(`calib_ld`: the shared load no longer pulls warp `4 (j / 128) + j % 4`'s sum).
`bodyMask` changes the second butterfly after the barrier from lane mask 2 to 1
(`calib_mask`: that shuffle no longer exchanges with lane `j xor 2`).
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend Sol.WarpEnv2

namespace Sol.RowSum2Calib

open Sol.RowSum2
open Sol.Red128.Kernel (bflySrc findPull ldSrc)

def bodyLd : Stmt := stmt_of% (mutate (include_str "rowsum_f32_tx128.ptx") 411 "%r173, %r172, 12" "%r173, %r172, 8") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyMask : Stmt := stmt_of% (mutate (include_str "rowsum_f32_tx128.ptx") 417 "%r179, %r178, 2, 31, -1" "%r179, %r178, 1, 31, -1") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

/-- The kernel with body `b`. -/
def KOf (b : Stmt) : Red128.Kernel := { K with body := b }

def pullsFrom (st : List Stg) (v : Var) (sf : Nat → Nat) : Bool :=
  match findPull v st with
  | some (src, _) => (List.range 256).all fun t => src t == sf t
  | none => false

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_ld : pullsFrom (KOf bodyLd).stgs (.warpValue 361 2 0) ldSrc = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_mask : pullsFrom (KOf bodyMask).stgs (.warpValue 364 0 0) (bflySrc 2) = true := by decide +kernel

end Sol.RowSum2Calib
