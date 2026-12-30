import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 9 to 11 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_9 : chunkOK 9 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_10 : chunkOK 10 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_11 : chunkOK 11 = true := by
  decide +kernel
end Sol.TcAnyS.K
