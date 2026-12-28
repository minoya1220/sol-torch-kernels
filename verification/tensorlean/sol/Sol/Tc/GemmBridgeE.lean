import Sol.Tc.GemmAddrE
import Sol.Tc.GemmLdTabG

/-! # The edge launch's shared trace is the full-tile trace's

Up to the first epilogue store test (place `kE`), the edge launch's trace runs the same
instructions as the full-tile launch's, in the same frames, and the checker recorded the same
`ldmatrix`, `mma`, shuffle, vector-load and store tables and the same copy destinations
(checked by the kernel). Only the copy sources and sizes differ. So the full-tile launch's
tables about places before `kE` hold here. -/

namespace Sol.Tc.GemmBridgeE
open PtxSem.Symbolic Sol.Tc.GemmRunE Sol.Tc.GemmPosE

theorem ldmL_eq : Sol.Tc.GemmRunE.ldmL = Sol.Tc.GemmRunG.ldmL := rfl
theorem mmaL_eq : Sol.Tc.GemmRunE.mmaL = Sol.Tc.GemmRunG.mmaL := rfl
theorem shflsL_eq : Sol.Tc.GemmRunE.shflsL = Sol.Tc.GemmRunG.shflsL := rfl
theorem ldvL_eq : Sol.Tc.GemmRunE.ldvL = Sol.Tc.GemmRunG.ldvL := rfl
theorem stwL_eq : Sol.Tc.GemmRunE.stwL = Sol.Tc.GemmRunG.stwL := rfl

/-- The copies' places and destination terms. -/
theorem cpaD_eq : Sol.Tc.GemmRunE.cpaSL.map (fun e => (e.1, e.2.1)) =
    Sol.Tc.GemmRunG.cpaL.map (fun e => (e.1, e.2.1)) := rfl

def tabChk : Bool := (List.range 3199).all fun k => tabAt 0 k == Sol.Tc.GemmPosG.tabAt k

set_option maxRecDepth 100000 in
theorem tabChk_ok : tabChk = true := by decide +kernel

theorem tabAt_eq {k : Nat} (hk : k < kE) : tabAt 0 k = Sol.Tc.GemmPosG.tabAt k := by
  have := List.all_eq_true.mp tabChk_ok k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp this

theorem tabAt_eq' (m : Nat) {k : Nat} (hk : k < kE) : tabAt m k = Sol.Tc.GemmPosG.tabAt k := by
  rw [tabAt_pre' m hk, tabAt_eq hk]

theorem kdAt_eq (m : Nat) {k : Nat} (hk : k < kE) : kdAt m k = Sol.Tc.GemmPosG.kdAt k := by
  unfold kdAt Sol.Tc.GemmPosG.kdAt
  rw [tabAt_eq' m hk]
  rcases (Sol.Tc.GemmPosG.tabAt k).1.1 with _ | s
  · rfl
  · cases Sol.Tc.GemmPosG.instrAt s <;> rfl

theorem frAt_eq (m : Nat) {k : Nat} (hk : k < kE) : frAt m k = Sol.Tc.GemmPosG.frAt k := by
  simp only [frAt, Sol.Tc.GemmPosG.frAt, tabAt_eq' m hk]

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

theorem dstN_eq (t : Nat) {q : Nat} (hq : q < kE) : Sol.Tc.GemmAddrE.dstN t q = Sol.Tc.GemmAddrG.dstN t q := by
  have h := lookup_fst ((Sol.Tc.GemmPosG.tabAt q).1.1 - 1, (Sol.Tc.GemmPosG.tabAt q).1.2) cpaD_eq
  simp only [Sol.Tc.GemmAddrE.dstN, Sol.Tc.GemmAddrG.dstN, Sol.Tc.GemmAddrE.cpaAt, Sol.Tc.GemmAddrG.cpaAt,
    tabAt_eq hq]
  revert h
  cases Sol.Tc.GemmRunE.cpaSL.lookup _ <;> cases Sol.Tc.GemmRunG.cpaL.lookup _ <;> simp_all

/-- The tails run no instruction of a kind the CTA proof tracks, and no shuffle. -/
def tailChk : Bool := (List.range 16).all fun m => (List.range (lenV m)).all fun j =>
  kdAt m (kE + j) == .other && (tabAt m (kE + j)).1.1 != Sol.Tc.GemmRun.shflSite + 1

set_option maxRecDepth 100000 in
theorem tailChk_ok : tailChk = true := by decide +kernel

theorem tail_chk {m : Nat} (hm : m < 16) {j : Nat} (hj : j < lenV m) :
    kdAt m (kE + j) = .other ∧ (tabAt m (kE + j)).1.1 ≠ Sol.Tc.GemmRun.shflSite + 1 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp tailChk_ok m (List.mem_range.mpr hm)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  exact this

theorem tail_other {m : Nat} (hm : m < 16) {j : Nat} (hj : j < lenV m) : kdAt m (kE + j) = .other :=
  (tail_chk hm hj).1

end Sol.Tc.GemmBridgeE
