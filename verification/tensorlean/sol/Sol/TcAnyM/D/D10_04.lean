import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10_04 : walkDM stw10 10 100 (ckD10.getD 4 s4134) (ckD10.getD 5 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
