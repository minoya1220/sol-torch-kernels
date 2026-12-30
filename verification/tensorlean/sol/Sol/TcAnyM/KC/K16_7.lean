import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
theorem chkK16_7 : (List.range' 3640 494).all (fun k => fw16.lookup k == keyF 9 k) = true := by decide +kernel

end Sol.TcAnyM
