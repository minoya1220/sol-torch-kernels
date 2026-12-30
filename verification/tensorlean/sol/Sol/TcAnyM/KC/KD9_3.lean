import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
theorem chkKD9_3 : (List.range' 1560 472).all (fun j => fwD9.lookup j == keyF 9 (4134 + j)) = true := by
  decide +kernel

end Sol.TcAnyM
