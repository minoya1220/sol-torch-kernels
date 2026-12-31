import Sol.TcAny.Walk
/-! Kernel-checked trip-shift positions, steps 2200 to 2377 of the K = 512 trace (trip 1's end). -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 2377, the start of trip 2. -/
def s2377 : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG 177 (ck 11)).getD cs0

set_option maxHeartbeats 0 in
theorem walk_11 : walkOK 177 (ck 11) s2377 = true := by
  decide +kernel
end Sol.TcAny
