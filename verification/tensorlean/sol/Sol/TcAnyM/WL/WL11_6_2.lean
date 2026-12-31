import Sol.TcAnyM.WVL

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wl11_6_2 : walkL 11 104 4 88 (ckD11.getD 31 s4134) = true := by decide +kernel

end Sol.TcAnyM.ThreadM
