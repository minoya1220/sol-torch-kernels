import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_25 : evW (iexL stw10) (decS 10) 100 2500 (ckD10.getD 25 s4134) (evIn evD10 2500 2600) (ckD10.getD 26 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
