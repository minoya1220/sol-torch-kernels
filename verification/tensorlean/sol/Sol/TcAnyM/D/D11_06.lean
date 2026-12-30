import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11_06 : walkDM stw11 11 100 (ckD11.getD 6 s4134) (ckD11.getD 7 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
