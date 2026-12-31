import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9_17 : walkDM stw9 9 100 (ckD9.getD 17 s4134) (ckD9.getD 18 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
