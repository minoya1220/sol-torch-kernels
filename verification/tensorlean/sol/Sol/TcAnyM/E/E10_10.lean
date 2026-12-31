import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_10 : evW (iexL stw10) (decS 10) 200 1000 (ckD10.getD 10 s4134) (evIn evD10 1000 1200) (ckD10.getD 12 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
