import Sol.RowSumTree
import Sol.Mutate

/-!
# Build calibration for the row-sum proof (fails by design)

Two broken copies of the row-sum kernel. Each theorem below is the check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodyMask` changes the
last butterfly shuffle's lane mask from 16 to 8 (`calib_mask`: the shuffle stages no longer form the
xor-1, 2, 4, 8, 16 tree). `bodyLoad` moves the 16-byte load in the window loop 16 bytes up
(`calib_load`: the per-lane partial sums no longer match `specP`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

namespace Sol.RowSumCalib

open Sol.RowSum

def bodyMask : Stmt := stmt_of% (mutate (include_str "rowsum_f32_tx32.ptx") 396 "%r164, %r163, 16, 31, -1" "%r164, %r163, 8, 31, -1") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyLoad : Stmt := stmt_of% (mutate (include_str "rowsum_f32_tx32.ptx") 205 "{%rd40, %rd41}, [%rd4]" "{%rd40, %rd41}, [%rd4+16]") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stagesOf (b : Stmt) : List (Nat × Nat × SymTerm) := ((recRun (decOf 0) initPureRegs0 b).map (·.2)).getD []

def POf (b : Stmt) : SymTerm := match stagesOf b with | (_, _, T) :: _ => T | [] => .const 0

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_mask : (stagesOf bodyMask).map (fun st => (st.1, st.2.1)) =
    (List.range 5).map (fun s => (site s, 2 ^ s)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_load :
    (List.range 256).all (fun j => Sol.AddConc.teq (foldC (ceT j) (POf bodyLoad)) (specP j)) = true := by
  decide +kernel

end Sol.RowSumCalib
