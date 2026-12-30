import Sol.TcAnyS.PrefixT
/-! Kernel checks: stretches 6 to 8 of the trace meet only K guards numbered at most 6. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem chunk_6 : chunkOK 6 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_7 : chunkOK 7 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem chunk_8 : chunkOK 8 = true := by
  decide +kernel
end Sol.TcAnyS.K
