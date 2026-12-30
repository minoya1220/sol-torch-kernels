import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f10_22 : evWG (iexL stw10) (decS 10) 200 2200 (ckD10.getD 22 s4134) (fwIn fwD10 2200 2400) (ckD10.getD 24 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
