import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f9_end : evWG (iexL stw9) (decS 9) 32 2000 (ckD9.getD 20 s4134) (fwIn fwD9 2000 2032) endD9.2 = true := by
  decide +kernel

end Sol.TcAnyM
