import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_14 : evWG iex (decS 16) 200 2800 (ck 14) (fwIn fw16 2800 3000) (ck 15) = true := by
  decide +kernel

end Sol.TcAnyM
