import Sol.TcAny.Walk
/-! Kernel-checked trip-shift positions, steps 1800 to 2000 of the K = 512 trace. -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walk_09 : walkOK 200 (ck 9) (ck 10) = true := by
  decide +kernel
end Sol.TcAny
