import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_18 : evWG (iexL stw11) (decS 11) 200 1800 (ckD11.getD 18 s4134) (fwIn fwD11 1800 2000) (ckD11.getD 20 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
