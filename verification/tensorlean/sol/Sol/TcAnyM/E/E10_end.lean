import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e10_end : evW (iexL stw10) (decS 10) 10 2600 (ckD10.getD 26 s4134) (evIn evD10 2600 2610) endD10.2 = true := by
  decide +kernel

end Sol.TcAnyM
