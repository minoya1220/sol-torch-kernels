import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9_end : walkDM stw9 9 32 (ckD9.getD 20 s4134) endD9.2 = true := by
  decide +kernel

end Sol.TcAnyM
