import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem e16_10 : evW iex (decS 16) 200 2000 (ck 10) (evIn ev16 2000 2200) (ck 11) = true := by
  decide +kernel

end Sol.TcAnyM
