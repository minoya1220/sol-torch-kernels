import Sol.TcAnyM.CVQ

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cq11_3_eq : codesQ 11 3 = cq11_3 := by decide +kernel

end Sol.TcAnyM.ThreadM
