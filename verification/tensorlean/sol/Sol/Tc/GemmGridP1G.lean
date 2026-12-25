import Sol.Tc.GemmGridDefG

namespace Sol.Tc.GemmGridG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output-write and copy-source checks for threads 32 to 63. -/
theorem wrOK_1 : wrOK 1 = true ∧ srcRangeOK 1 = true := ⟨by decide +kernel, by decide +kernel⟩

end Sol.Tc.GemmGridG
