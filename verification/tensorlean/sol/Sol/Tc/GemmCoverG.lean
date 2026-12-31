import Sol.Tc.GemmOutTabG

/-! # The output writes cover the C tile

The step at each output place records exactly `wrLitG`'s writes (`wrAtOK`), and the 2048 write
cells, sorted, are the C tile's 2048 4-byte cells (`coverOK`). -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmGridG Sol.Tc.GemmInstrG
open Checks

variable [GK] [Checks]

end Sol.Tc.GemmOutG
