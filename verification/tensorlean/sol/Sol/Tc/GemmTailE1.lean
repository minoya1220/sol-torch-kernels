import Sol.Tc.GemmTailE

/-! Kernel-checked tails of the GEMM's trace, store-branch choices 8 to 15. -/

namespace Sol.Tc.GemmRunE

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem tailOK_1 : ∀ m, 8 ≤ m → m < 16 → tailOK m = true := by
  decide +kernel

end Sol.Tc.GemmRunE
