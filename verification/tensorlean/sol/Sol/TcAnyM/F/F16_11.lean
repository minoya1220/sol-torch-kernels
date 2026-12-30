import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_11 : evWG iex (decS 16) 200 2200 (ck 11) (fwIn fw16 2200 2400) (ck 12) = true := by
  decide +kernel

end Sol.TcAnyM
