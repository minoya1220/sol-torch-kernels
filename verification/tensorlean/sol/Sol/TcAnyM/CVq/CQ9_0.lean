import Sol.TcAnyM.CVQ

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cq9_0_eq : codesQ 9 0 = cq9_0 := by decide +kernel

end Sol.TcAnyM.ThreadM
