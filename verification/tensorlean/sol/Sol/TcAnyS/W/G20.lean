import Sol.TcAnyS.TCong
import Sol.TcAnyS.W.Base
/-! Kernel checks: the K guards met in one trip from step 4134 (for 16 tiles), in two stretches. -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem guards_20 : guardsTo 66 s4134 (ck 21) = some [] := by
  decide +kernel
end Sol.TcAnyS.K
