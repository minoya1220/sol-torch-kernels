import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e11_30 : evW (iexL stw11) (decS 11) 100 3000 (ckD11.getD 30 s4134) (evIn evD11 3000 3100) (ckD11.getD 31 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
