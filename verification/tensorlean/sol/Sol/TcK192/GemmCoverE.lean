import Sol.TcK192.GemmOutTabE

/-! # The edge launch's output writes: where each choice records them, and the cells they cover

A choice that takes store branch `b` records block `b`'s writes at step `kE + posT m b` of its tail
(`posOKE`), and the 2048 write cells, sorted, are the C tile's 2048 4-byte cells (`coverOKE`). -/

namespace Sol.TcK192.GemmOutE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK192.GemmRunE Sol.TcK192.GemmGridE
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- Where choice `m`'s tail records block `b`'s writes, when it takes branch `b`. -/
def posT (m b : Nat) : Nat :=
  ([[9, 32, 55, 75], [0, 24, 47, 67], [9, 0, 41, 61], [0, 0, 33, 53], [9, 32, 0, 61], [0, 24, 0, 53],
    [9, 0, 0, 47], [0, 0, 0, 39], [9, 32, 55, 0], [0, 24, 47, 0], [9, 0, 41, 0], [0, 0, 33, 0],
    [9, 32, 0, 0], [0, 24, 0, 0], [9, 0, 0, 0], [0, 0, 0, 0]].getD m []).getD b 0

/-- The writes the tail step `j` of choice `m` records, by `tstep`. -/
def wrAtT (m j : Nat) : Option (List SymGlobalWrite) :=
  ((cstepN Sol.Tc.Gemm.body iex (decV m) j cEndLE).bind (cdecode Sol.Tc.Gemm.body)).bind fun s =>
    (tstep iex (decV m) s).map (·.2.writes)

/-- Two write lists, the same. -/
def wsEq (l l' : List SymGlobalWrite) : Bool := l.length == l'.length && (List.zip l l').all fun (w, w') => wEq w w'

def posOKE : Bool := (List.range 16).all fun m => (List.range 4).all fun b =>
  (bv m).getD b true || match wrAtT m (posT m b) with
    | some l => wsEq l (wb.getD b [])
    | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem posOKE_ok : posOKE = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverOKE_ok : coverOKE = true := by decide +kernel

end Sol.TcK192.GemmOutE
