import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e9_02 : evW (iexL stw9) (decS 9) 200 200 (ckD9.getD 2 s4134) (evIn evD9 200 400) (ckD9.getD 4 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
