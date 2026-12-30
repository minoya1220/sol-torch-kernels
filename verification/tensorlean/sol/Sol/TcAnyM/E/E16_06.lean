import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_06 : evW iex (decS 16) 200 1200 (ck 6) (evIn ev16 1200 1400) (ck 7) = true := by
  decide +kernel

end Sol.TcAnyM
