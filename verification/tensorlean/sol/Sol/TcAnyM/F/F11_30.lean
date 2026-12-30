import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_30 : evWG (iexL stw11) (decS 11) 100 3000 (ckD11.getD 30 s4134) (fwIn fwD11 3000 3100) (ckD11.getD 31 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
