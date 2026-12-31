import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_20 : evWG (iexL stw11) (decS 11) 200 2000 (ckD11.getD 20 s4134) (fwIn fwD11 2000 2200) (ckD11.getD 22 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
