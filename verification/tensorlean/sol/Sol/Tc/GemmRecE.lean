import Sol.Tc.Lit
import Sol.Tc.GemmDefsE

/-! # Recording the literals of `GKE` (as `GemmRecG`) -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG (GK InfoL nT)

namespace Sol.Tc.GemmRunE

/-- The start: no tables. -/
def rec0 : GKE where
  recLE := ([], [], [], [], [], [], []); cksE := []; cEndLE := ⟨[.sub []], initPureRegs0, false⟩; tabsE := []
  gsE := []; lensV := []; cEndsV := []; tabsV := []

variable [GK]

def recTables : TablesE := match resG with
  | .ok (_, r, _, s) => (r.shfls, r.T.ldm, r.T.mma, r.T.cpa, r.T.ldv, r.T.stw, s)
  | .error _ => ([], [], [], [], [], [], [])

variable [GKE]

def recCks : List CSt := ckFrom (kE / 200 + 1) cs0
def recCEnd : CSt := (cstepN Sol.Tc.Gemm.body iex decAllE (kE % 200) (ck (kE / 200))).getD cs0
def recTabs : List (List InfoL) :=
  (List.range (kE / 200 + 1)).map fun j => tabFrom (if j = kE / 200 then kE % 200 else 200) (ck j)
def recGs : List SymTerm :=
  ((runB 400 [false, false, false, false] [] 0 cEndLE).map fun (_, ps, _) => ps.map (·.1)).getD []
def recLens : List Nat := (List.range 16).map fun m => lenFrom (decV m) 400 0 cEndLE
def recCEnds : List CSt :=
  (List.range 16).map fun m => (cstepN Sol.Tc.Gemm.body iex (decV m) (lenV m) cEndLE).getD cs0
def recTabsV : List (List InfoL) := (List.range 16).map fun m => tabFromD (decV m) (lenV m) cEndLE

end Sol.Tc.GemmRunE
