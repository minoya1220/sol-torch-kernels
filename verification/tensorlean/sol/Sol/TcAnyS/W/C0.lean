import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 0 to 2 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_0 : chunkOK 0 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_1 : chunkOK 1 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_2 : chunkOK 2 = true := by
  decide +kernel
end Sol.TcAnyS.K
