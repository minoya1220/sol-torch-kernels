import Sol.TcAny.Walk
/-! Kernel-checked trip-shift position, step 1799 of the K = 512 trace (trip 1's first). -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 1799, the start of trip 1. -/
def s1799 : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG 199 (ck 8)).getD cs0

set_option maxHeartbeats 0 in
theorem walk_08 : walkOK 1 s1799 (ck 9) = true := by
  decide +kernel
end Sol.TcAny
