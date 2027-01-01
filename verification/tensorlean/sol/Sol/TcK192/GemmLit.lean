import Sol.Tc.GemmRecG

/-! # The recorded trace of the full-tile GEMM at K = 192, as literals (`GemmRecG`) -/

open PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG

namespace Sol.TcK192

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g0 : GK := rec0 3 192 16
#lit Sol.TcK192.tablesL : TablesL := letI := g0; recTables
def g1 : GK := { g0 with recLG := tablesL }
#lit Sol.TcK192.cksL : List CSt := letI := g1; recCks
def g2 : GK := { g1 with cksG := cksL }
#lit Sol.TcK192.cEndL : CSt := letI := g2; recCEnd
#lit Sol.TcK192.tabsL : List (List InfoL) := letI := g2; recTabs
def g3 : GK := { g2 with cEndLG := cEndL, tabsG := tabsL }
#lit Sol.TcK192.ldmL : List Nat := letI := g3; recPos .ldm
#lit Sol.TcK192.mmaL : List Nat := letI := g3; recPos .mma
def g4 : GK := { g3 with ldmPosL := ldmL, mmaPosL := mmaL }
#lit Sol.TcK192.ldTabL : List (List Nat) := letI := g4; recLdTab
#lit Sol.TcK192.wrTL : List Nat := letI := g4; recWrT
#lit Sol.TcK192.cpaKeysL : List (Nat × Nat) := letI := g4; recCpaKeys
#lit Sol.TcK192.ldKeysL : List (Nat × Nat) := letI := g4; recLdKeys
def g5 : GK := { g4 with ldTab := ldTabL, wrT := wrTL, cpaKeyL := cpaKeysL, ldKeyL := ldKeysL }
#lit Sol.TcK192.srcL : List (List (Bool × Nat)) := letI := g5; recSrc
def g6 : GK := { g5 with srcLT := srcL }
#lit Sol.TcK192.rowL : List (List (Nat × Nat × Nat)) := letI := g6; recRowT
#lit Sol.TcK192.wrT2L : List (List Nat) := letI := g6; recWrT2
#lit Sol.TcK192.wrL : List (SymTerm × SymTerm) := letI := g6; recWrLit

/-- The data of K = 192. -/
instance gk : GK where
  nT := 3; KK := 192; nH := 16
  recLG := tablesL; cksG := cksL; cEndLG := cEndL; tabsG := tabsL; ldmPosL := ldmL; mmaPosL := mmaL
  ldTab := ldTabL; wrT := wrTL; cpaKeyL := cpaKeysL; ldKeyL := ldKeysL; srcLT := srcL; rowTG := rowL
  wrT2G := wrT2L; wrLitG := wrL

end Sol.TcK192
