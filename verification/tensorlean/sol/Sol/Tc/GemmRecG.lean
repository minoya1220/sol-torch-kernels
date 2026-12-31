import Sol.Tc.Lit
import Sol.Tc.GemmDefsG

/-! # Recording the literals of `GK`

The formulas for the tables of a `GK`, each computed from the ones before it: a file `TcK*/Lit` evaluates
them in order with `#lit` and builds the instance `gk`. Nothing here is trusted: the checks of
`GemmChecksG` tie the literals to the trace. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG Sol.Tc.GemmFragG Sol.Tc.GemmOutG Sol.Tc.GemmEpiTabG
open Sol.Tc.GemmThreadG Sol.Tc.GemmWarpG Sol.Tc.GemmEnvG Sol.Tc.GemmGridG

deriving instance Lean.ToExpr for Sol.Tc.SymTc.CSt

namespace Sol.Tc.GemmRunG

/-- The start: K and no tables. -/
def rec0 (n : Nat) (kk : Int) (h : Nat) : GK where
  nT := n; KK := kk; nH := h; recLG := ([], [], [], [], [], []); cksG := []; cEndLG := cs0; tabsG := []
  ldmPosL := []; mmaPosL := []; ldTab := []; wrT := []; cpaKeyL := []; ldKeyL := []; srcLT := []; rowTG := []
  wrT2G := []; wrLitG := []

variable [GK]

def recTables : TablesL := (recG.shfls, recG.T.ldm, recG.T.mma, recG.T.cpa, recG.T.ldv, recG.T.stw)
def recCks : List CSt := ckFrom (nEnd / 200 + 1) cs0
def recCEnd : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG (nEnd % 200) (ck (nEnd / 200))).getD cs0

def recTabs : List (List InfoL) :=
  (List.range (nEnd / 200 + 1)).map fun j => tabFrom (if j = nEnd / 200 then nEnd % 200 else 200) (ck j)

def recPos (d : Kd) : List Nat := (List.range nEnd).filter fun k => kdAt k == d
def recCpaKeys : List (Nat × Nat) := cpaPos.map keyAt
def recLdKeys : List (Nat × Nat) := ldmPosL.map keyAt
def recSrc : List (List (Bool × Nat)) :=
  (List.range 128).map fun t => (List.range (8 * nT)).map fun i => locOf (srcPK t i)
def recWrT2 : List (List Nat) := (List.range 128).map fun t => (List.range 32).map fun x => wrT.getD (32 * t + x) 0

/-- The copy that wrote each row an `ldmatrix` reads: the last one its address names before the last barrier. -/
def recLdTab : List (List Nat) :=
  let q := cpaPos.toArray
  let dst : Array (Array Nat) := q.map fun k => (Array.range 128).map fun o => dstN o k
  ldmPosL.map fun k =>
    let b := barsL.getD (ph k - 1) 0
    let l := lw (b + 1)
    let m : Std.HashMap Nat Nat := (List.range q.size).foldl (fun m i =>
      if q.getD i 0 < b ∧ cm (q.getD i 0) < l then
        (List.range 128).foldl (fun m o => m.insert ((dst.getD i #[]).getD o 0) (64 * o + i)) m
      else m) {}
    (List.range 128).map fun t => (m.get? (ldAddr k t)).getD 0

/-- The store that wrote each element a shared load of the epilogue reads. -/
def recWrT : List Nat :=
  let m : Std.HashMap Nat Nat := (List.range 2048).foldl (fun m e => m.insert (stA (e / 16) (711 + e % 16)) e) {}
  (List.range 4096).map fun x =>
    let A := ldA (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
    (m.get? (A - A % 8)).getD 0

def recRowT : List (List (Nat × Nat × Nat)) := (List.range (32 * nT)).map fun ki =>
  (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w, RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
    boF (mmaSites.getD (ki % 32) 0) (ki / 32))

def recWrLit : List (SymTerm × SymTerm) :=
  match wrList 896, wrList 919, wrList 942, wrList 962 with
  | some l1, some l2, some l3, some l4 => (l1 ++ l2 ++ l3 ++ l4).map fun w => (w.addr, w.val)
  | _, _, _, _ => []

end Sol.Tc.GemmRunG
