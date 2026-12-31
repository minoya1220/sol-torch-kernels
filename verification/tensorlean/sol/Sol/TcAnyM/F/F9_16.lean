import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f9_16 : evWG (iexL stw9) (decS 9) 200 1600 (ckD9.getD 16 s4134) (fwIn fwD9 1600 1800) (ckD9.getD 18 s4134) = true := by
  decide +kernel

end Sol.TcAnyM
