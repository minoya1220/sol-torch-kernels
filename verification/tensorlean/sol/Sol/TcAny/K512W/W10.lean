import Sol.TcAny.Walk
/-! Kernel-checked trip-shift positions, steps 2000 to 2200 of the K = 512 trace. -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walk_10 : walkOK 200 (ck 10) (ck 11) = true := by
  decide +kernel
end Sol.TcAny
