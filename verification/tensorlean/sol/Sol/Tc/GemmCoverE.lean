import Sol.Tc.GemmOutTabE

/-! # The edge launch's output writes: where each choice records them, and the cells they cover

A choice that takes store branch `b` records block `b`'s writes at step `kE + posT m b` of its tail
(`posOKE`), and the 2048 write cells, sorted, are the C tile's 2048 4-byte cells (`coverOKE`). -/

namespace Sol.Tc.GemmOutE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmGridE
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

end Sol.Tc.GemmOutE
