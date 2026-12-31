import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_02 : evW iex (decS 16) 200 400 (ck 2) (evIn ev16 400 600) (ck 3) = true := by
  decide +kernel

end Sol.TcAnyM
