import Sol.TcAnyM.LdTabDefT

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.TermEquiv

set_option maxRecDepth 100000 in
theorem ldEnt_6 : (List.range' 156 26).all (fun i => (TL.ldm[i]?).all ldEntOK) = true := by decide +kernel

end Sol.TcAnyM.ThreadM
