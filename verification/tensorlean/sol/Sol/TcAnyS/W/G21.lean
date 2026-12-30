import Sol.TcAnyS.TCong
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem guards_21 : guardsOf 512 (ck 21) = some [(true, 6), (false, 6)] := by
  decide +kernel
end Sol.TcAnyS.K
