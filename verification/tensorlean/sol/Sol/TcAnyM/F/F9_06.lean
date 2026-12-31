import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f9_06 : evWG (iexL stw9) (decS 9) 200 600 (ckD9.getD 6 s4134) (fwIn fwD9 600 800) (ckD9.getD 8 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
