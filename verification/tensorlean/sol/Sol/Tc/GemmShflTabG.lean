import Sol.Tc.GemmLdTabG

/-! # The shuffle's site and place

The body has one shuffle site, and the trace reaches it only before the first barrier (checked by
the kernel). -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc
open Checks

variable [GK] [Checks]

theorem shflSiteOK_ok : shflSiteOK = true := by decide +kernel

end Sol.Tc.GemmAddrG
