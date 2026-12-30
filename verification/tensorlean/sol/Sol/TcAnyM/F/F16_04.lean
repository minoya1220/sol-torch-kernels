import Sol.TcAnyM.FwIn

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f16_04 : evWG iex (decS 16) 200 800 (ck 4) (fwIn fw16 800 1000) (ck 5) = true := by
  decide +kernel

end Sol.TcAnyM
