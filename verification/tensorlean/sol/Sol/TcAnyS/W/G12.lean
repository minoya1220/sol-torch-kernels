import Sol.TcAnyS.TCong
/-! Kernel check: the K guards met in one trip from step 2400 (for 16 tiles). -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem guards_12 : guardsOf 578 (ck 12) = some [(true, 3), (false, 3)] := by
  decide +kernel
end Sol.TcAnyS.K
