import Sol.TcK512.GemmGridDefG

namespace Sol.TcK512.GemmGridG
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output-write and copy-source checks for threads 0 to 31. -/
theorem wrOK_0 : wrOK 0 = true ∧ srcRangeOK 0 = true := ⟨by decide +kernel, by decide +kernel⟩

end Sol.TcK512.GemmGridG
