import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f10_18 : evWG (iexL stw10) (decS 10) 200 1800 (ckD10.getD 18 s4134) (fwIn fwD10 1800 2000) (ckD10.getD 20 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
