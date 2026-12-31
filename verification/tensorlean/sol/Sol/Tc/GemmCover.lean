import Sol.Tc.GemmOutTab

/-! # The output writes cover the C tile

The step at each output place records exactly `wrLit`'s writes (`wrAtOK`), and the 2048 write
addresses, sorted, are the C tile's 2048 4-byte cells (`coverOK`). -/

namespace Sol.Tc.GemmOut
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRun Sol.Tc.GemmAddr Sol.Tc.GemmInv Sol.Tc.GemmPos
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmGrid Sol.Tc.GemmFoot

/-- The writes the step at `3200 + m` records, by `tstep`. -/
def wrAt' (m : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN Sol.Tc.Gemm.body iex decAll m (ck 16) with
  | some c => (cdecode Sol.Tc.Gemm.body c).bind fun s => (tstep iex decAll s).map (·.2.writes)
  | none => none

def wrAtOK : Bool :=
  match wrAt' 8, wrAt' 31, wrAt' 54, wrAt' 74 with
  | some l1, some l2, some l3, some l4 => wrLit.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLit (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrAtOK_ok : wrAtOK = true := by decide +kernel

/-- The output addresses, by write and thread. -/
def outAddrs : List Nat := wrLit.flatMap fun (ad, _) => (List.range 128).map fun t => ((evalTidOnly t ad).getD 0).toNat

def coverOK : Bool := msort 12 outAddrs == (List.range 2048).map fun x => cB.toNat + 4 * x

set_option maxRecDepth 100000 in
theorem coverOK_ok : coverOK = true := by decide +kernel

end Sol.Tc.GemmOut
