import Sol.Tc.GemmRecG

/-! # The recorded trace of the full-tile GEMM at K = 256, as literals (`GemmRecG`) -/

open PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG

namespace Sol.TcK256

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g0 : GK := rec0 4 256 16
#lit Sol.TcK256.tablesL : TablesL := letI := g0; recTables
def g1 : GK := { g0 with recLG := tablesL }
#lit Sol.TcK256.cksL : List CSt := letI := g1; recCks
def g2 : GK := { g1 with cksG := cksL }
#lit Sol.TcK256.cEndL : CSt := letI := g2; recCEnd
#lit Sol.TcK256.tabsL : List (List InfoL) := letI := g2; recTabs
def g3 : GK := { g2 with cEndLG := cEndL, tabsG := tabsL }
#lit Sol.TcK256.ldmL : List Nat := letI := g3; recPos .ldm
#lit Sol.TcK256.mmaL : List Nat := letI := g3; recPos .mma
def g4 : GK := { g3 with ldmPosL := ldmL, mmaPosL := mmaL }
#lit Sol.TcK256.ldTabL : List (List Nat) := letI := g4; recLdTab
#lit Sol.TcK256.wrTL : List Nat := letI := g4; recWrT
#lit Sol.TcK256.cpaKeysL : List (Nat × Nat) := letI := g4; recCpaKeys
#lit Sol.TcK256.ldKeysL : List (Nat × Nat) := letI := g4; recLdKeys
def g5 : GK := { g4 with ldTab := ldTabL, wrT := wrTL, cpaKeyL := cpaKeysL, ldKeyL := ldKeysL }
#lit Sol.TcK256.srcL : List (List (Bool × Nat)) := letI := g5; recSrc
def g6 : GK := { g5 with srcLT := srcL }
#lit Sol.TcK256.rowL : List (List (Nat × Nat × Nat)) := letI := g6; recRowT
#lit Sol.TcK256.wrT2L : List (List Nat) := letI := g6; recWrT2
#lit Sol.TcK256.wrL : List (SymTerm × SymTerm) := letI := g6; recWrLit

/-- The data of K = 256. -/
instance gk : GK where
  nT := 4; KK := 256; nH := 16
  recLG := tablesL; cksG := cksL; cEndLG := cEndL; tabsG := tabsL; ldmPosL := ldmL; mmaPosL := mmaL
  ldTab := ldTabL; wrT := wrTL; cpaKeyL := cpaKeysL; ldKeyL := ldKeysL; srcLT := srcL; rowTG := rowL
  wrT2G := wrT2L; wrLitG := wrL

end Sol.TcK256
