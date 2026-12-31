import Sol.Tc.GemmOutTabG

/-! # The output writes cover the C tile

The step at each output place records exactly `wrLitG`'s writes (`wrAtOK`), and the 2048 write
cells, sorted, are the C tile's 2048 4-byte cells (`coverOK`). -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmGridG Sol.Tc.GemmFootG

/-- The writes the step at `3200 + m` records, by `tstep`. -/
def wrAt' (m : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN Sol.Tc.Gemm.body iex decAllG m (ck 16) with
  | some c => (cdecode Sol.Tc.Gemm.body c).bind fun s => (tstep iex decAllG s).map (·.2.writes)
  | none => none

def wrAtOK : Bool :=
  match wrAt' 8, wrAt' 31, wrAt' 54, wrAt' 74 with
  | some l1, some l2, some l3, some l4 => wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrAtOK_ok : wrAtOK = true := by decide +kernel

/-- The output cells, by write and thread, as `64 r + cc`. -/
def outCodes : List Nat := wrLitG.flatMap fun (ad, _) => (List.range 128).map fun t =>
  match Sol.Tc.Poly.pev (CT t) ad with
  | some p => 64 * (decRC p).1 + (decRC p).2
  | none => 0

def coverOK : Bool := msort 12 outCodes == (List.range 2048).map fun x => 2 * x

set_option maxRecDepth 100000 in
theorem coverOK_ok : coverOK = true := by decide +kernel

end Sol.Tc.GemmOutG
