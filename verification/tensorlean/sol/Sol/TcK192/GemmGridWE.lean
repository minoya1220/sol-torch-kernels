import Sol.TcK192.GemmGridDefE

namespace Sol.TcK192.GemmGridE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every choice's tail writes only writes of the blocks whose branch it takes. -/
theorem wrWalkOK_ok : wrWalkOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wb_len : wb.length = 4 := by decide +kernel

end Sol.TcK192.GemmGridE
