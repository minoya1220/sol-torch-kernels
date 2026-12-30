import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11_end : walkDM stw11 11 88 (ckD11.getD 31 s4134) endD11.2 = true := by
  decide +kernel

end Sol.TcAnyM
