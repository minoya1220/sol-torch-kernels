import Sol.TcK192.GemmAddrE
import Sol.TcK192.GemmLdTabG

/-! # The edge launch's shared trace is the full-tile trace's

Up to the first epilogue store test (place `kE`), the edge launch's trace runs the same
instructions as the full-tile launch's, in the same frames, and the checker recorded the same
`ldmatrix`, `mma`, shuffle, vector-load and store tables and the same copy destinations
(checked by the kernel). Only the copy sources and sizes differ. So the full-tile launch's
tables about places before `kE` hold here. -/

namespace Sol.TcK192.GemmBridgeE
open Sol.Tc
open PtxSem.Symbolic Sol.TcK192.GemmRunE Sol.TcK192.GemmPosE

theorem ldmL_eq : Sol.TcK192.GemmRunE.ldmL = Sol.TcK192.GemmRunG.ldmL := rfl
theorem mmaL_eq : Sol.TcK192.GemmRunE.mmaL = Sol.TcK192.GemmRunG.mmaL := rfl
theorem shflsL_eq : Sol.TcK192.GemmRunE.shflsL = Sol.TcK192.GemmRunG.shflsL := rfl
theorem ldvL_eq : Sol.TcK192.GemmRunE.ldvL = Sol.TcK192.GemmRunG.ldvL := rfl
theorem stwL_eq : Sol.TcK192.GemmRunE.stwL = Sol.TcK192.GemmRunG.stwL := rfl

/-- The copies' places and destination terms. -/
theorem cpaD_eq : Sol.TcK192.GemmRunE.cpaSL.map (fun e => (e.1, e.2.1)) =
    Sol.TcK192.GemmRunG.cpaL.map (fun e => (e.1, e.2.1)) := rfl

def tabChk : Bool := (List.range 2621).all fun k => tabAt 0 k == Sol.TcK192.GemmPosG.tabAt k

set_option maxRecDepth 100000 in
theorem tabChk_ok : tabChk = true := by decide +kernel

theorem tabAt_eq {k : Nat} (hk : k < kE) : tabAt 0 k = Sol.TcK192.GemmPosG.tabAt k := by
  have := List.all_eq_true.mp tabChk_ok k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp this

theorem tabAt_eq' (m : Nat) {k : Nat} (hk : k < kE) : tabAt m k = Sol.TcK192.GemmPosG.tabAt k := by
  rw [tabAt_pre' m hk, tabAt_eq hk]

theorem kdAt_eq (m : Nat) {k : Nat} (hk : k < kE) : kdAt m k = Sol.TcK192.GemmPosG.kdAt k := by
  unfold kdAt Sol.TcK192.GemmPosG.kdAt
  rw [tabAt_eq' m hk]
  rcases (Sol.TcK192.GemmPosG.tabAt k).1.1 with _ | s
  · rfl
  · cases Sol.TcK192.GemmPosG.instrAt s <;> rfl

theorem frAt_eq (m : Nat) {k : Nat} (hk : k < kE) : frAt m k = Sol.TcK192.GemmPosG.frAt k := by
  simp only [frAt, Sol.TcK192.GemmPosG.frAt, tabAt_eq' m hk]

theorem lookup_fst {α β γ γ' : Type} [BEq α] (key : α) : ∀ {l : List (α × β × γ)} {l' : List (α × β × γ')},
    l.map (fun e => (e.1, e.2.1)) = l'.map (fun e => (e.1, e.2.1)) →
    (l.lookup key).map (·.1) = (l'.lookup key).map (·.1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [List.lookup, h1]
    cases key == y.1
    · exact lookup_fst key h3
    · simp [h2]

theorem dstN_eq (t : Nat) {q : Nat} (hq : q < kE) : Sol.TcK192.GemmAddrE.dstN t q = Sol.TcK192.GemmAddrG.dstN t q := by
  have h := lookup_fst ((Sol.TcK192.GemmPosG.tabAt q).1.1 - 1, (Sol.TcK192.GemmPosG.tabAt q).1.2) cpaD_eq
  simp only [Sol.TcK192.GemmAddrE.dstN, Sol.TcK192.GemmAddrG.dstN, Sol.TcK192.GemmAddrE.cpaAt, Sol.TcK192.GemmAddrG.cpaAt,
    tabAt_eq hq]
  revert h
  cases Sol.TcK192.GemmRunE.cpaSL.lookup _ <;> cases Sol.TcK192.GemmRunG.cpaL.lookup _ <;> simp_all

/-- The tails run no instruction of a kind the CTA proof tracks, and no shuffle. -/
def tailChk : Bool := (List.range 16).all fun m => (List.range (lenV m)).all fun j =>
  kdAt m (kE + j) == .other && (tabAt m (kE + j)).1.1 != Sol.TcK192.GemmRun.shflSite + 1

set_option maxRecDepth 100000 in
theorem tailChk_ok : tailChk = true := by decide +kernel

theorem tail_chk {m : Nat} (hm : m < 16) {j : Nat} (hj : j < lenV m) :
    kdAt m (kE + j) = .other ∧ (tabAt m (kE + j)).1.1 ≠ Sol.TcK192.GemmRun.shflSite + 1 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp tailChk_ok m (List.mem_range.mpr hm)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  exact this

theorem tail_other {m : Nat} (hm : m < 16) {j : Nat} (hj : j < lenV m) : kdAt m (kE + j) = .other :=
  (tail_chk hm hj).1

end Sol.TcK192.GemmBridgeE
