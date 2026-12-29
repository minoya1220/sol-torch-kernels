import Sol.TcK512.GemmTraceE
import Sol.Tc.CodedTraceT

/-! # The epilogue's store branches, one trace per choice

At the trace's end (`cEnd`, step 3,199) the threads reach the epilogue's four store branches, whose
tests (`gsE`, row or column past the matrix) lanes answer differently. For each of the 16 choices
`m` of the four answers (`bv m`), `decV m` decides them so; under it the trace goes on to the
kernel's `ret` (`tailOK`, kernel-checked in `Sol.TcK512.GemmTailE0`, `Sol.TcK512.GemmTailE1`). A thread
follows the trace of its own answers. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxHeartbeats 0

/-- The guard of the branch the coded state `c` is at, if it is one. -/
def headG (c : CSt) : Option SymTerm := match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.ite g _ _) => some (c.regs.guard g)
    | _ => none
  | [] => none

/-- Decisions: every lane's (`decAllE`), else the answer `ps` gives the guard. -/
def decL (ps : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  match decAllE g with
  | some x => some x
  | none => (ps.find? fun p => symTermEq g p.1).map (·.2)

/-- From `c`, each branch `decL` leaves open answered by the next of `bs`: the steps taken, the
branches answered, the state where it stops. -/
def runB : Nat → List Bool → List (SymTerm × Bool) → Nat → CSt → Option (Nat × List (SymTerm × Bool) × CSt)
  | 0, _, _, _, _ => none
  | f + 1, bs, ps, n, c => match ctstep Sol.Tc.Gemm.body iex (decL ps) c with
    | some (c', _) => runB f bs ps (n + 1) c'
    | none => match headG c, bs with
      | some g, b :: bs' => if (decL ps g).isNone then runB f bs' (ps ++ [(g, b)]) n c else none
      | _, _ => some (n, ps, c)

set_option maxRecDepth 100000 in
-- The four store branches' guards, recorded from one run.
#lit gsE : List SymTerm := ((runB 400 [false, false, false, false] [] 0 cEndLE).map fun (_, ps, _) => ps.map (·.1)).getD []

/-- Choice `m`'s answers: bit `j` of `m` is the answer to the `j`-th branch (`true`: skip the store). -/
def bv (m : Nat) : List Bool := (List.range 4).map fun j => (m / 2 ^ j) % 2 == 1

/-- Choice `m`'s decisions. -/
def decV (m : Nat) : SymTerm → Option Bool := decL (gsE.zip (bv m))

/-- The infos of `m` states from `s`, under `dec`. -/
def tabFromD (dec : SymTerm → Option Bool) : Nat → CSt → List ((Nat × Nat) × List Frame × Option Int × Option Int)
  | 0, _ => []
  | m + 1, s => ginfo s :: match ctstep Sol.Tc.Gemm.body iex dec s with
    | some (s', _) => tabFromD dec m s'
    | none => []

/-- The number of steps from `c` to where the trace stops, under `dec` (at most `f`). -/
def lenFrom (dec : SymTerm → Option Bool) : Nat → Nat → CSt → Nat
  | 0, n, _ => n
  | f + 1, n, c => match ctstep Sol.Tc.Gemm.body iex dec c with
    | some (c', _) => lenFrom dec f (n + 1) c'
    | none => n

set_option maxRecDepth 100000 in
-- Each choice's tail length.
#lit lensV : List Nat := (List.range 16).map fun m => lenFrom (decV m) 400 0 cEndLE

/-- Choice `m`'s tail length. -/
def lenV (m : Nat) : Nat := lensV.getD m 0

set_option maxRecDepth 100000 in
-- Each choice's end state.
#lit cEndsV : List CSt := (List.range 16).map fun m => (cstepN Sol.Tc.Gemm.body iex (decV m) (lenV m) cEndLE).getD cs0

/-- Choice `m`'s end state. -/
def cEndV (m : Nat) : CSt := cEndsV.getD m cs0

set_option maxRecDepth 100000 in
-- Each choice's tail table.
#lit tabsV : List (List ((Nat × Nat) × List Frame × Option Int × Option Int)) :=
  (List.range 16).map fun m => tabFromD (decV m) (lenV m) cEndLE

/-- Choice `m`'s tail table. -/
def tabV (m : Nat) : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabsV.getD m []

/-- Choice `m`'s tail: its table, and an end with nothing left to run. -/
def tailOK (m : Nat) : Bool :=
  stretchTabOK Sol.Tc.Gemm.body iex (decV m) ginfo (lenV m) cEndLE (cEndV m) (tabV m) && (cEndV m).fr.isEmpty

end Sol.TcK512.GemmRunE
