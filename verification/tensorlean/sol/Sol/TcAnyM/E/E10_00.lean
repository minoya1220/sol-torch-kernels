import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_00 : evW (iexL stw10) (decS 10) 200 0 (ckD10.getD 0 s4134) (evIn evD10 0 200) (ckD10.getD 2 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
