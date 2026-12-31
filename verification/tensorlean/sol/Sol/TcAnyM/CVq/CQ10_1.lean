import Sol.TcAnyM.CVQ

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cq10_1_eq : codesQ 10 1 = cq10_1 := by decide +kernel

end Sol.TcAnyM.ThreadM
