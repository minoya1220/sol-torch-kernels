import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e9_18 : evW (iexL stw9) (decS 9) 200 1800 (ckD9.getD 18 s4134) (evIn evD9 1800 2000) (ckD9.getD 20 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
