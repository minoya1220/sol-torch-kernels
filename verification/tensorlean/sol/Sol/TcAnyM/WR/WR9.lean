import Sol.TcAnyM.WRN

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyS.K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wr9 : walkR 9 132 (ckD9.getD 19 s4134) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem addRn9 : addRnB stw9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows9 : rowsB stw9 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
