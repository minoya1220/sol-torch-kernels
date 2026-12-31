import Sol.Tc.GemmDefsG

/-! # What the kernel checks of where the full-tile trace writes

The trace's output steps record exactly the writes `wrLitG` (`wrAtOK`), and the 2048 write cells, sorted, are the C
tile's 2048 4-byte cells (`coverOK`). In a file of their own, so that the recordings don't depend on them. -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert

variable [GK]

/-- The writes that step `578 nT + j` records. -/
def wrAt' (j : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with
  | some c => (cdecode Sol.Tc.Gemm.body c).bind fun s => (tstep iex decAllG s).map (·.2.writes)
  | none => none

def wrAtOK : Bool :=
  match wrAt' 896, wrAt' 919, wrAt' 942, wrAt' 962 with
  | some l1, some l2, some l3, some l4 => wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

/-- The output cells, by write and thread, as `64 r + cc`. -/
def outCodes : List Nat := wrLitG.flatMap fun (ad, _) => (List.range 128).map fun t =>
  match Sol.Tc.Poly.pev (CT t) ad with
  | some p => 64 * (decRC p).1 + (decRC p).2
  | none => 0

def coverOK : Bool := msort 12 outCodes == (List.range 2048).map fun x => 2 * x

end Sol.Tc.GemmOutG
