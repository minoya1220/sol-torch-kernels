import Sol.TcAnyM.GridWT

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ww10_1 : walkW stw10 10 1 110 (ckD10.getD 25 s4134) = true := by decide +kernel

end Sol.TcAnyM
