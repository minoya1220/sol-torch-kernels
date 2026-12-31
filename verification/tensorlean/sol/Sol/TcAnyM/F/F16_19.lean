import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_19 : evWG iex (decS 16) 200 3800 (ck 19) (fwIn fw16 3800 4000) (ck 20) = true := by
  decide +kernel

end Sol.TcAnyM
