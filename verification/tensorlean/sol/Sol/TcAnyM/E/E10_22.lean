import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_22 : evW (iexL stw10) (decS 10) 200 2200 (ckD10.getD 22 s4134) (evIn evD10 2200 2400) (ckD10.getD 24 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
