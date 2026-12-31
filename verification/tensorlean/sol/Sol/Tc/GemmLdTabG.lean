import Sol.Tc.GemmAddrG

/-! # Which copy each `ldmatrix` row reads

For each of the trace's (16 * nT + 4) `ldmatrix` places and each thread, the copy (thread and copy place) that
wrote the 16-byte row the thread names, with the pipeline's conditions on it: issued before the
phase's opening barrier, waited for before that barrier, and not overwritten before the phase's
closing barrier (checked by the kernel). -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Checks

variable [GK] [Checks]

end Sol.Tc.GemmAddrG
