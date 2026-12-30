import Sol.TcAnyM.GridWT

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ww11_3 : walkW stw11 11 3 88 (ckD11.getD 31 s4134) = true := by decide +kernel

end Sol.TcAnyM
