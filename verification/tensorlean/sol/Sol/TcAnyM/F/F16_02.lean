import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_02 : evWG iex (decS 16) 200 400 (ck 2) (fwIn fw16 400 600) (ck 3) = true := by
  decide +kernel

end Sol.TcAnyM
