import Sol.TcAnyM.CVQ

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cq11_2_eq : codesQ 11 2 = cq11_2 := by decide +kernel

end Sol.TcAnyM.ThreadM
