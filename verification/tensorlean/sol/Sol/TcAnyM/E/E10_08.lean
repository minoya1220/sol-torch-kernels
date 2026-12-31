import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_08 : evW (iexL stw10) (decS 10) 200 800 (ckD10.getD 8 s4134) (evIn evD10 800 1000) (ckD10.getD 10 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
