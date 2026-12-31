import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10_12 : walkDM stw10 10 100 (ckD10.getD 12 s4134) (ckD10.getD 13 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
