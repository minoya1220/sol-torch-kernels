import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 18 to 20 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_18 : chunkOK 18 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_19 : chunkOK 19 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_20 : chunkOK 20 = true := by
  decide +kernel
end Sol.TcAnyS.K
