import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f9_00 : evWG (iexL stw9) (decS 9) 200 0 (ckD9.getD 0 s4134) (fwIn fwD9 0 200) (ckD9.getD 2 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
