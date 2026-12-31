import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_01 : evWG iex (decS 16) 200 200 (ck 1) (fwIn fw16 200 400) (ck 2) = true := by
  decide +kernel

end Sol.TcAnyM
