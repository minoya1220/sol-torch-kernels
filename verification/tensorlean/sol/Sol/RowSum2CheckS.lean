import Sol.RowSum2Theorem

open PtxSem.Symbolic.Reconstruct.WarpBfly

namespace Sol.RowSum2

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
/-- Kernel-decided: the exchange steps are well formed and match the shuffles and the shared store
and load; the body fits the CTA proof. -/
theorem stgs_ok : Sol.WarpEnv2.stgWF stgs = true ∧ okVars = true ∧ okBcast = true ∧ okActs = true ∧
    okSites = true ∧ okOne = true ∧ okStAddr = true ∧ okLd = true ∧ okShfl = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem body_ok : contOK [body] = true ∧ collOK2 body = true := by decide +kernel

end Sol.RowSum2
