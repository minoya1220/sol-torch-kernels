import Sol.TcAnyM.WRN

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wr10 : walkR 10 110 (ckD10.getD 25 s4134) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem addRn10 : addRnB stw10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows10 : rowsB stw10 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
