import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f11_end : evWG (iexL stw11) (decS 11) 88 3100 (ckD11.getD 31 s4134) (fwIn fwD11 3100 3188) endD11.2 = true := by
  decide +kernel

end Sol.TcAnyM
