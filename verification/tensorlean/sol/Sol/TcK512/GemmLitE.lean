import Sol.Tc.GemmRecE
import Sol.TcK512.GemmLit

/-! # The recorded trace of the edge-tile GEMM at K = 512, as literals (`GemmRecE`) -/

open PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunE
open Sol.Tc.GemmRunG (InfoL)

namespace Sol.TcK512

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def e0 : GKE := rec0
#lit Sol.TcK512.tablesE : TablesE := recTables
def e1 : GKE := { e0 with recLE := tablesE }
#lit Sol.TcK512.cksE : List CSt := letI := e1; recCks
def e2 : GKE := { e1 with cksE := cksE }
#lit Sol.TcK512.cEndE : CSt := letI := e2; recCEnd
#lit Sol.TcK512.tabsE : List (List InfoL) := letI := e2; recTabs
def e3 : GKE := { e2 with cEndLE := cEndE, tabsE := tabsE }
#lit Sol.TcK512.gsE : List SymTerm := letI := e3; recGs
def e4 : GKE := { e3 with gsE := gsE }
#lit Sol.TcK512.lensE : List Nat := letI := e4; recLens
def e5 : GKE := { e4 with lensV := lensE }
#lit Sol.TcK512.cEndsE : List CSt := letI := e5; recCEnds
#lit Sol.TcK512.tabsVE : List (List InfoL) := letI := e5; recTabsV

/-- The edge-tile data of K = 512. -/
instance gkE : GKE where
  recLE := tablesE; cksE := cksE; cEndLE := cEndE; tabsE := tabsE
  gsE := gsE; lensV := lensE; cEndsV := cEndsE; tabsV := tabsVE

end Sol.TcK512
