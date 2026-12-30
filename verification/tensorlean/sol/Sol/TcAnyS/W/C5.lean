import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 15 to 17 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_15 : chunkOK 15 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_16 : chunkOK 16 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_17 : chunkOK 17 = true := by
  decide +kernel
end Sol.TcAnyS.K
