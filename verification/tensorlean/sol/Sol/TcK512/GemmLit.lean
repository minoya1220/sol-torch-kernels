import Sol.Tc.GemmRecG

/-! # The recorded trace of the full-tile GEMM at K = 512, as literals (`GemmRecG`) -/

open PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG

namespace Sol.TcK512

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def g0 : GK := rec0 8 512 32
#lit Sol.TcK512.tablesL : TablesL := letI := g0; recTables
def g1 : GK := { g0 with recLG := tablesL }
#lit Sol.TcK512.cksL : List CSt := letI := g1; recCks
def g2 : GK := { g1 with cksG := cksL }
#lit Sol.TcK512.cEndL : CSt := letI := g2; recCEnd
#lit Sol.TcK512.tabsL : List (List InfoL) := letI := g2; recTabs
def g3 : GK := { g2 with cEndLG := cEndL, tabsG := tabsL }
#lit Sol.TcK512.ldmL : List Nat := letI := g3; recPos .ldm
#lit Sol.TcK512.mmaL : List Nat := letI := g3; recPos .mma
def g4 : GK := { g3 with ldmPosL := ldmL, mmaPosL := mmaL }
#lit Sol.TcK512.ldTabL : List (List Nat) := letI := g4; recLdTab
#lit Sol.TcK512.wrTL : List Nat := letI := g4; recWrT
#lit Sol.TcK512.cpaKeysL : List (Nat × Nat) := letI := g4; recCpaKeys
#lit Sol.TcK512.ldKeysL : List (Nat × Nat) := letI := g4; recLdKeys
def g5 : GK := { g4 with ldTab := ldTabL, wrT := wrTL, cpaKeyL := cpaKeysL, ldKeyL := ldKeysL }
#lit Sol.TcK512.srcL : List (List (Bool × Nat)) := letI := g5; recSrc
def g6 : GK := { g5 with srcLT := srcL }
#lit Sol.TcK512.rowL : List (List (Nat × Nat × Nat)) := letI := g6; recRowT
#lit Sol.TcK512.wrT2L : List (List Nat) := letI := g6; recWrT2
#lit Sol.TcK512.wrL : List (SymTerm × SymTerm) := letI := g6; recWrLit

/-- The data of K = 512. -/
instance gk : GK where
  nT := 8; KK := 512; nH := 32
  recLG := tablesL; cksG := cksL; cEndLG := cEndL; tabsG := tabsL; ldmPosL := ldmL; mmaPosL := mmaL
  ldTab := ldTabL; wrT := wrTL; cpaKeyL := cpaKeysL; ldKeyL := ldKeysL; srcLT := srcL; rowTG := rowL
  wrT2G := wrT2L; wrLitG := wrL

end Sol.TcK512
