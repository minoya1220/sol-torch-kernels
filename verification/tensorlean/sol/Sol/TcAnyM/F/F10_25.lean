import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f10_25 : evWG (iexL stw10) (decS 10) 100 2500 (ckD10.getD 25 s4134) (fwIn fwD10 2500 2600) (ckD10.getD 26 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
