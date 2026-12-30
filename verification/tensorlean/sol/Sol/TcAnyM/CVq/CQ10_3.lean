import Sol.TcAnyM.CVQ

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cq10_3_eq : codesQ 10 3 = cq10_3 := by decide +kernel

end Sol.TcAnyM.ThreadM
