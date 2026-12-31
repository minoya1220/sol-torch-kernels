import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_26 : evWG (iexL stw11) (decS 11) 200 2600 (ckD11.getD 26 s4134) (fwIn fwD11 2600 2800) (ckD11.getD 28 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
