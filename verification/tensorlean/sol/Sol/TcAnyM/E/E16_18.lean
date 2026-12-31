import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_18 : evW iex (decS 16) 200 3600 (ck 18) (evIn ev16 3600 3800) (ck 19) = true := by
  decide +kernel

end Sol.TcAnyM
