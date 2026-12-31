import Sol.TcAny.Walk
/-! Kernel-checked trip-shift positions, steps 2200 to 2378 of the K = 512 trace. -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 2378, one step into trip 2. -/
def s2378 : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG 178 (ck 11)).getD cs0

set_option maxHeartbeats 0 in
theorem walk_11b : walkOK 178 (ck 11) s2378 = true := by
  decide +kernel
end Sol.TcAny
