import Sol.TcAnyM.KeyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
theorem chkK16_4 : (List.range' 2080 520).all (fun k => fw16.lookup k == keyF 9 k) = true := by decide +kernel

end Sol.TcAnyM
