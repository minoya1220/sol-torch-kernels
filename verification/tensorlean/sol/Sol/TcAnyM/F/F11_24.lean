import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_24 : evWG (iexL stw11) (decS 11) 200 2400 (ckD11.getD 24 s4134) (fwIn fwD11 2400 2600) (ckD11.getD 26 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
