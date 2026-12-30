import Sol.TcAnyM.WVL

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wl10_7_1 : walkL 10 116 4 110 (ckD10.getD 25 s4134) = true := by decide +kernel

end Sol.TcAnyM.ThreadM
