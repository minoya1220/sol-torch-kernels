import Sol.TcAnyM.DrainLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10_end : walkDM stw10 10 10 (ckD10.getD 26 s4134) endD10.2 = true := by
  decide +kernel

end Sol.TcAnyM
