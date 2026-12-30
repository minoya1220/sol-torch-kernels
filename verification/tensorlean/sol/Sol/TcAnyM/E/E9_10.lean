import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e9_10 : evW (iexL stw9) (decS 9) 200 1000 (ckD9.getD 10 s4134) (evIn evD9 1000 1200) (ckD9.getD 12 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
