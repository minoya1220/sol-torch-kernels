import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 12 to 14 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_12 : chunkOK 12 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_13 : chunkOK 13 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_14 : chunkOK 14 = true := by
  decide +kernel
end Sol.TcAnyS.K
