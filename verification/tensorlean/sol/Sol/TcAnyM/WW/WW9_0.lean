import Sol.TcAnyM.GridWT

namespace Sol.TcAnyM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ww9_0 : walkW stw9 9 0 132 (ckD9.getD 19 s4134) = true := by decide +kernel

end Sol.TcAnyM
