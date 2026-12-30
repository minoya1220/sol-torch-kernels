import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 3 to 5 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_3 : chunkOK 3 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_4 : chunkOK 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_5 : chunkOK 5 = true := by
  decide +kernel
end Sol.TcAnyS.K
