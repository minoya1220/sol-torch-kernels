import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_05 : evWG iex (decS 16) 200 1000 (ck 5) (fwIn fw16 1000 1200) (ck 6) = true := by
  decide +kernel

end Sol.TcAnyM
