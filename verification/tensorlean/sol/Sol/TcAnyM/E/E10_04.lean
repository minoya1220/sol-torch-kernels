import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_04 : evW (iexL stw10) (decS 10) 200 400 (ckD10.getD 4 s4134) (evIn evD10 400 600) (ckD10.getD 6 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
