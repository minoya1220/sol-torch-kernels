import Sol.TcAnyM.OneExecM
import Sol.TcAnyS.W.Base

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p_13 : preW 200 (ck 13) (ck 14) = true := by
  decide +kernel

end Sol.TcAnyM
