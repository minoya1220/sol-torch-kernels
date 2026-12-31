import Sol.TcK192.GemmTailE

/-! Kernel-checked tails of the GEMM's trace, store-branch choices 0 to 7. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem tailOK_0 : ∀ m, 0 ≤ m → m < 8 → tailOK m = true := by
  decide +kernel

end Sol.TcK192.GemmRunE
