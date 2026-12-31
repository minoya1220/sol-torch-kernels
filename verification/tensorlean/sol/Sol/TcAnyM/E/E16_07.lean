import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_07 : evW iex (decS 16) 200 1400 (ck 7) (evIn ev16 1400 1600) (ck 8) = true := by
  decide +kernel

end Sol.TcAnyM
