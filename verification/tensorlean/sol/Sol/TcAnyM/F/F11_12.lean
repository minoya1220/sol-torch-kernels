import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_12 : evWG (iexL stw11) (decS 11) 200 1200 (ckD11.getD 12 s4134) (fwIn fwD11 1200 1400) (ckD11.getD 14 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
