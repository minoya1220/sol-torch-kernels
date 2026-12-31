import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_06 : evWG (iexL stw11) (decS 11) 200 600 (ckD11.getD 6 s4134) (fwIn fwD11 600 800) (ckD11.getD 8 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
