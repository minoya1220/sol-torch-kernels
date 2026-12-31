import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_08 : evW iex (decS 16) 200 1600 (ck 8) (evIn ev16 1600 1800) (ck 9) = true := by
  decide +kernel

end Sol.TcAnyM
