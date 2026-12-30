import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_13 : evW iex (decS 16) 200 2600 (ck 13) (evIn ev16 2600 2800) (ck 14) = true := by
  decide +kernel

end Sol.TcAnyM
