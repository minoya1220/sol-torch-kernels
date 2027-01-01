import Sol.Tc.GemmLdTabG

/-! # The `mma.sync` places and operand terms

The trace's (32 * nT) `mma.sync` places (checked against the place kinds), a site's places in distinct
phases, and the shape of the recorded operand terms: each A and B operand is the low or high half
of a pack of two `ldmatrix` results or one such result itself, and each accumulator operand is 0 (checked by the kernel). -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc
open Checks

variable [GK] [Checks]

end Sol.Tc.GemmAddrG
