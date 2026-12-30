import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_12 : evW iex (decS 16) 200 2400 (ck 12) (evIn ev16 2400 2600) (ck 13) = true := by
  decide +kernel

end Sol.TcAnyM
