import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_04 : evW iex (decS 16) 200 800 (ck 4) (evIn ev16 800 1000) (ck 5) = true := by
  decide +kernel

end Sol.TcAnyM
