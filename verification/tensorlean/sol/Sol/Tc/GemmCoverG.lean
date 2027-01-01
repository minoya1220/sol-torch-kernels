import Sol.Tc.GemmDefsG

/-! # What the kernel checks of where the full-tile trace writes

The 2048 write cells, sorted, are the C tile's 2048 4-byte cells (`coverOK`). In a file of its own, so that the
recordings don't depend on it. -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert

variable [GK]

/-- The output cells, by write and thread, as `64 r + cc`. -/
def outCodes : List Nat := wrLitG.flatMap fun (ad, _) => (List.range 128).map fun t =>
  match Sol.Tc.Poly.pev (CT t) ad with
  | some p => 64 * (decRC p).1 + (decRC p).2
  | none => 0

def coverOK : Bool := msort 12 outCodes == (List.range 2048).map fun x => 2 * x

end Sol.Tc.GemmOutG
