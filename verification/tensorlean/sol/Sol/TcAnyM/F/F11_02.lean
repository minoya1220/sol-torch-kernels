import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_02 : evWG (iexL stw11) (decS 11) 200 200 (ckD11.getD 2 s4134) (fwIn fwD11 200 400) (ckD11.getD 4 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
