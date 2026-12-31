import Sol.TcAnyM.WRN

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wr11 : walkR 11 88 (ckD11.getD 31 s4134) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem addRn11 : addRnB stw11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows11 : rowsB stw11 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
