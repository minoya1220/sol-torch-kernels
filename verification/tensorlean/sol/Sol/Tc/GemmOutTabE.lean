import Sol.Tc.GemmFragE
import Sol.Tc.GemmOutTabG

/-! # The edge launch's output tables

Each of choice 0's 16 output writes (`wb`, four blocks of four) has, for each thread, the address of
C's cell at tile row `r`, column `cc` (`outPE`), its block's test compares row `64 cx + r` with `M`
and column `64 cy + 8 ⌊cc / 8⌋` with `N`, and its two halves are the sums of row `r` of A against
rows `cc` and `cc + 1` of B (`cellOK`, as for full tiles). The trace's epilogue tables are the
full-tile ones, so `cellOK` is reused. -/

namespace Sol.Tc.GemmOutE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmGridE
open Sol.Tc.GemmOutG (cellOK valVars)
open Sol.Tc.Poly (Poly pev eval sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

end Sol.Tc.GemmOutE
