import ErrBounds.WelfordStep

/-!
# Welford's state along a plan, and the variance

`plan_welford`: for every plan whose elements lie in `[lo, hi]`, the computed state and the bound
recursion `wbnd` are good together: same count, mean within `α`, `M` within `β`.
`var_err` adds the finish `M / (n - correction)`; `row_var_err` states it for the kernel's row
plan in terms of the row's sums.
-/

noncomputable section

namespace ErrBounds

open Finset

variable {o : WOps} {p : WPar} {lo hi : ℝ}

theorem lsum_id_sum (L : List ℝ) : lsum (fun y => y) L = L.sum := by
  induction L with
  | nil => simp
  | cons y L ih => simp [ih]

/-- The data bounds the step lemmas need, from the elements' range. -/
structure Range (p : WPar) (lo hi : ℝ) : Prop where
  hD : p.D = hi - lo
  hlo : |lo| ≤ p.X
  hhi : |hi| ≤ p.X

theorem in_range_abs {lo hi a b : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) : |a - b| ≤ hi - lo := by
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem in_range_X {lo hi a X : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hlo : |lo| ≤ X) (hhi : |hi| ≤ X) : |a| ≤ X := by
  rw [abs_le] at *; constructor <;> linarith [ha.1, ha.2, hlo.1, hhi.2]

theorem upd_wgood (H : WHyp o p) (hR : Range p lo hi) {S : List ℝ} {st bd : Option (ℕ × ℝ × ℝ)} {x : ℝ}
    (hG : WGood S st bd) (hS : ∀ y ∈ S ++ [x], lo ≤ y ∧ y ≤ hi) :
    WGood (S ++ [x]) (wupd o st x) (bupd p bd x) := by
  match st, bd, hG with
  | none, none, hG =>
    simp only [WGood] at hG; subst hG
    simp [wupd, bupd, WGood, wmean, wm2, mom1, mom2]
  | some (k, μh, Mh), some (k', α, β), ⟨hkk, hk, hne, hα, hβ, eμ, eM⟩ =>
    subst hkk
    have hx := hS x (by simp)
    have hSr : ∀ y ∈ S, lo ≤ y ∧ y ≤ hi := fun y hy => hS y (by simp [hy])
    have hne' : S ++ [x] ≠ [] := by simp
    have hμ := wmean_bounds hSr hne
    have hμ' := wmean_bounds hS hne'
    have hM' := wm2_bounds hS hne'
    have k1 : (1 : ℝ) ≤ k := by rw [hk]; exact_mod_cast List.length_pos_of_ne_nil hne
    have e1 : wmean (S ++ [x]) = wmean S + (x - wmean S) / ((k : ℝ) + 1) := by rw [wmean_snoc hne, hk]
    have e2 : wm2 (S ++ [x]) = wm2 S + (x - wmean S) * (x - (wmean S + (x - wmean S) / ((k : ℝ) + 1))) := by
      rw [wm2_snoc hne, e1]
    have hlen : ((S ++ [x]).length : ℝ) = k + 1 := by simp [hk]
    obtain ⟨hA, hB⟩ := wupd_val H k1 hα hβ (by rw [hR.hD]; exact in_range_abs hx hμ)
      (by rw [hR.hD, ← e1]; exact in_range_abs hx hμ') (by rw [← e1]; exact in_range_X hμ' hR.hlo hR.hhi)
      (by rw [← e2, abs_of_nonneg hM'.1, hR.hD, ← hlen]; exact hM'.2) eμ eM
    refine ⟨rfl, by simp [hk], hne', (abs_nonneg _).trans hA, (abs_nonneg _).trans hB, ?_, ?_⟩
    · rw [e1]; exact hA
    · rw [e2]; exact hB

theorem comb_wgood (H : WHyp o p) (hR : Range p lo hi) {Sa Sb : List ℝ} {a b ba bb : Option (ℕ × ℝ × ℝ)}
    (ha : WGood Sa a ba) (hb : WGood Sb b bb) (hS : ∀ y ∈ Sa ++ Sb, lo ≤ y ∧ y ≤ hi) :
    WGood (Sa ++ Sb) (wcomb o a b) (bcomb p ba bb) := by
  match a, ba, b, bb, ha, hb with
  | none, none, b, bb, ha, hb =>
    simp only [WGood] at ha; subst ha; simpa [wcomb, bcomb] using hb
  | some x, some y, none, none, ha, hb =>
    simp only [WGood] at hb; subst hb; simpa [wcomb, bcomb] using ha
  | some (ka, μha, Mha), some (ka', αa, βa), some (kb, μhb, Mhb), some (kb', αb, βb),
      ⟨hka, hla, hnea, hαa, hβa, eμa, eMa⟩, ⟨hkb, hlb, hneb, hαb, hβb, eμb, eMb⟩ =>
    subst hka; subst hkb
    have hSa : ∀ y ∈ Sa, lo ≤ y ∧ y ≤ hi := fun y hy => hS y (List.mem_append_left _ hy)
    have hSb : ∀ y ∈ Sb, lo ≤ y ∧ y ≤ hi := fun y hy => hS y (List.mem_append_right _ hy)
    have hne : Sa ++ Sb ≠ [] := by simp [hnea]
    have ma := wmean_bounds hSa hnea
    have mb := wmean_bounds hSb hneb
    have m := wmean_bounds hS hne
    have Ma := wm2_bounds hSa hnea
    have Mb := wm2_bounds hSb hneb
    have M := wm2_bounds hS hne
    have k1 : (1 : ℝ) ≤ ka := by rw [hla]; exact_mod_cast List.length_pos_of_ne_nil hnea
    have k2 : (1 : ℝ) ≤ kb := by rw [hlb]; exact_mod_cast List.length_pos_of_ne_nil hneb
    have e1 : wmean (Sa ++ Sb) = wmean Sa + (wmean Sb - wmean Sa) * ((kb : ℝ) / ((ka : ℝ) + kb)) := by
      rw [wmean_append hnea hneb, hla, hlb]
    have e2 : wm2 (Sa ++ Sb) = wm2 Sa + wm2 Sb +
        (wmean Sb - wmean Sa) * (wmean Sb - wmean Sa) * ka * ((kb : ℝ) / ((ka : ℝ) + kb)) := by
      rw [wm2_append hnea hneb, hla, hlb]
    have hlen : ((Sa ++ Sb).length : ℝ) = ka + kb := by simp [hla, hlb]
    have hα := le_max_left αa αb
    obtain ⟨hA, hB⟩ := wcomb_val H k1 k2 (le_max_of_le_left hαa) hβa hβb
      (by rw [hR.hD]; exact in_range_abs mb ma) (by rw [← e1]; exact in_range_X m hR.hlo hR.hhi)
      Ma.1 Mb.1 (by rw [hR.hD]; have := Ma.2; have := Mb.2; rw [hla] at *; rw [hlb] at *; nlinarith)
      (by rw [← e2, abs_of_nonneg M.1, hR.hD, ← hlen]; exact M.2)
      (eμa.trans (le_max_left _ _)) (eμb.trans (le_max_right _ _)) eMa eMb
    refine ⟨rfl, by simp [hla, hlb], hne, (abs_nonneg _).trans hA, (abs_nonneg _).trans hB, ?_, ?_⟩
    · rw [e1]; push_cast; exact hA
    · rw [e2]; push_cast; exact hB

theorem chain_wgood (H : WHyp o p) (hR : Range p lo hi) :
    ∀ (xs S : List ℝ) (st bd : Option (ℕ × ℝ × ℝ)), WGood S st bd → (∀ y ∈ S ++ xs, lo ≤ y ∧ y ≤ hi) →
      WGood (S ++ xs) (xs.foldl (wupd o) st) (xs.foldl (bupd p) bd)
  | [], S, st, bd, hG, _ => by simpa using hG
  | x :: xs, S, st, bd, hG, hS => by
    have k := upd_wgood H hR hG (fun y hy => hS y (by simp at hy ⊢; tauto))
    have := chain_wgood H hR xs (S ++ [x]) _ _ k (by simpa using hS)
    simpa using this

/-- The Welford state of any plan, with its bound. -/
theorem plan_welford (H : WHyp o p) (hR : Range p lo hi) :
    ∀ P : Plan, (∀ y ∈ P.elems, lo ≤ y ∧ y ≤ hi) → WGood P.elems (wstate o P) (wbnd p P)
  | .chain xs, hS => by
    have := chain_wgood H hR xs [] none none (by simp [WGood]) (by simpa using hS)
    simpa [wstate, wbnd] using this
  | .node l r, hS => by
    have hl := plan_welford H hR l (fun y hy => hS y (by simp [hy]))
    have hr := plan_welford H hR r (fun y hy => hS y (by simp [hy]))
    simpa [wstate, wbnd] using comb_wgood H hR hl hr hS

/-- The variance's finish `M / q`, `q = n - correction > 0`. -/
theorem var_err (H : WHyp o p) {Mh M β q : ℝ} (hq : 0 < q) (hM : 0 ≤ M) (e : |Mh - M| ≤ β) :
    |o.div Mh q - M / q| ≤ (β + p.ud * (M + β)) / q + p.η := by
  have h := H.div Mh q
  have a1 : |Mh / q| ≤ (M + β) / q := by
    rw [abs_div, abs_of_pos hq]; apply div_le_div_of_nonneg_right _ hq.le
    have := abs_le_of_sub e; rwa [abs_of_nonneg hM] at this
  have a2 : |Mh / q - M / q| ≤ β / q := by
    rw [← sub_div, abs_div, abs_of_pos hq]; exact div_le_div_of_nonneg_right e hq.le
  have a3 : p.ud * |Mh / q| ≤ p.ud * ((M + β) / q) := mul_le_mul_of_nonneg_left a1 H.hud
  have e2 : (β + p.ud * (M + β)) / q = β / q + p.ud * ((M + β) / q) := by ring
  rw [e2]
  calc _ ≤ |o.div Mh q - Mh / q| + |Mh / q - M / q| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The kernel's row plan: the state's count is `n`, its mean within `α` of `∑ x / n`, and its
`M` within `β` of `∑ x² - (∑ x)² / n`, for the `(n, α, β)` that `wbnd` gives. -/
theorem row_welford (H : WHyp o p) (hR : Range p lo hi) (x : ℕ → ℝ) (n shift kv ktx S T : ℕ) (hS : 0 < S)
    (hT : n + shift ≤ T * S * 2 ^ ktx * 2 ^ kv) (hn : 0 < n) (hx : ∀ i < n, lo ≤ x i ∧ x i ≤ hi) :
    ∃ μh Mh α β, wstate o (rowPlan x n shift kv ktx S T) = some (n, μh, Mh) ∧
      wbnd p (rowPlan x n shift kv ktx S T) = some (n, α, β) ∧
      |μh - (∑ i ∈ range n, x i) / n| ≤ α ∧
      |Mh - (∑ i ∈ range n, x i ^ 2 - (∑ i ∈ range n, x i) ^ 2 / n)| ≤ β := by
  set P := rowPlan x n shift kv ktx S T
  have hmem := plan_mem x n shift kv ktx S T hS hT
  have hG := plan_welford H hR P (fun y hy => by obtain ⟨i, hi, rfl⟩ := (hmem y).1 hy; exact hx i hi)
  have hlen := plan_length x n shift kv ktx S T hS hT
  have s1 : mom1 P.elems = ∑ i ∈ range n, x i := by
    unfold mom1; rw [← lsum_id_sum]; exact plan_sum (fun y => y) x n shift kv ktx S T hS hT
  have s2 : mom2 P.elems = ∑ i ∈ range n, x i ^ 2 := plan_sum (fun y => y ^ 2) x n shift kv ktx S T hS hT
  match hst : wstate o P, hbd : wbnd p P, hG with
  | none, none, hG =>
    exfalso; simp only [WGood] at hG
    have := (hmem (x 0)).2 ⟨0, hn, rfl⟩; rw [hG] at this; simp at this
  | some (k, μh, Mh), some (k', α, β), ⟨hkk, hk, _, _, _, eμ, eM⟩ =>
    subst hkk
    have hkn : k = n := by exact_mod_cast hk.trans (by exact_mod_cast hlen)
    subst hkn
    refine ⟨μh, Mh, α, β, rfl, rfl, ?_, ?_⟩
    · unfold wmean at eμ; rwa [s1, hlen] at eμ
    · unfold wm2 at eM; rwa [s1, s2, hlen] at eM
  | none, some _, hG => exact hG.elim
  | some _, none, hG => exact hG.elim

end ErrBounds

end
