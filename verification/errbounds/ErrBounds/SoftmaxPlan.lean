import ErrBounds.Softmax

/-!
# The softmax state along a plan, and the softmax output

`upd_good` and `comb_good` show that one update or merge turns relative error `θ` into
`ρ (1 + θ) - 1`; `plan_good` follows by induction, so a plan of height `h` ends within
`ρ ^ h - 1`. `out_err` bounds the epilogue's output `exp(x - m) * (1 / ŝ)` and `round_out` the
final conversion to a 16-bit output.

`inR` marks the row's elements: the exp model `hE` is assumed only for pairs of them.
-/

noncomputable section

namespace ErrBounds

variable {ex : ℝ → ℝ} {o : SMOps} {u εE ηE ηm N : ℝ} {inR : ℝ → Prop}

/-- The hypotheses of the softmax theorems, in one place. -/
structure SMHyp (ex : ℝ → ℝ) (o : SMOps) (u εE ηE ηm : ℝ) (inR : ℝ → Prop) : Prop where
  hex : ExpLike ex
  hu : 0 ≤ u
  hεE : 0 ≤ εE
  hηE : 0 ≤ ηE
  hηm : 0 ≤ ηm
  hadd : RelAdd u o.add
  hma : MaModel u ηm o.ma
  hE : ∀ a b, inR a → inR b → a ≤ b → |o.E a b - ex (a - b)| ≤ εE * ex (a - b) + ηE

theorem rho_ge_one (hu : 0 ≤ u) (hεE : 0 ≤ εE) (hηE : 0 ≤ ηE) (hηm : 0 ≤ ηm) (hN : 0 ≤ N) :
    1 ≤ rho u εE ηE ηm N := by
  unfold rho
  have h1 := one_le_pow_of_nonneg hu 2
  have h2 : 1 ≤ 1 + εE + N * ηE + ηm := by nlinarith
  nlinarith

theorem good_mono {θ θ' : ℝ} {S : List ℝ} {st : Option (ℝ × ℝ)} (hx : ExpLike ex) (h : θ ≤ θ')
    (hG : Good ex θ S st) : Good ex θ' S st := by
  match st, hG with
  | none, hG => exact hG
  | some (m, s), ⟨h1, h2, h3⟩ =>
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right h (esum_nonneg hx m S))⟩

theorem good_nil {θ : ℝ} {st : Option (ℝ × ℝ)} (h : Good ex θ [] st) : st = none := by
  match st, h with
  | none, _ => rfl
  | some (m, s), ⟨hm, _, _⟩ => simp at hm

theorem step_le (hu : 0 ≤ u) (hεE : 0 ≤ εE) (hηE : 0 ≤ ηE) (hηm : 0 ≤ ηm) (hN : 1 ≤ N) {θ : ℝ}
    (hθ : 0 ≤ θ) : θ ≤ rho u εE ηE ηm N * (1 + θ) - 1 := by
  have := rho_ge_one hu hεE hηE hηm (by linarith : (0:ℝ) ≤ N)
  nlinarith

/-- Two sums with the same reference, added. -/
theorem plain_good (H : SMHyp ex o u εE ηE ηm inR) {θ X Y X' Y' : ℝ} (hθ : 0 ≤ θ) (hN1 : 1 ≤ N) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (eX : |X' - X| ≤ θ * X) (eY : |Y' - Y| ≤ (θ + εE) * Y + ηE) :
    |o.add X' Y' - (X + Y)| ≤ (rho u εE ηE ηm N * (1 + θ) - 1) * (X + Y) := by
  have hu := H.hu; have hε := H.hεE; have hη := H.hηE; have hm := H.hηm
  refine (plain_add hu H.hadd (α := θ + εE) (β₁ := 0) (by linarith) hY (by linarith) (by linarith) le_rfl hη
    (by nlinarith) eY).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ 1) (by linarith))
  have k1 : 1 + (θ + εE) + 0 + ηE ≤ (1 + εE + N * ηE + ηm) * (1 + θ) := by
    nlinarith [le_mul_of_one_le_left hη hN1, mul_nonneg hθ (by positivity : 0 ≤ εE + N * ηE + ηm)]
  have k2 : 1 + u ≤ (1 + u) ^ 2 := by nlinarith
  rw [rho, mul_assoc]
  exact mul_le_mul k2 k1 (by positivity) (by positivity)

/-- The state with the smaller maximum `m` rescaled to `m'` and added to the other. -/
theorem rescale_good (H : SMHyp ex o u εE ηE ηm inR) {θ m s m' s' : ℝ} {S S' : List ℝ} (hθ : 0 ≤ θ)
    (hG : Good ex θ S (some (m, s))) (hG' : Good ex θ S' (some (m', s'))) (hle : m ≤ m') (hm : inR m) (hm' : inR m')
    (hlen : (S.length : ℝ) ≤ N) :
    |o.ma s (o.E m m') s' - (esum ex m' S + esum ex m' S')| ≤
      (rho u εE ηE ηm N * (1 + θ) - 1) * (esum ex m' S + esum ex m' S') := by
  have hx := H.hex
  rw [esum_shift hx m m' S]
  exact rescale_add H.hu H.hεE H.hηE H.hηm H.hma hθ (esum_nonneg hx m S) ((esum_le_length hx hG.2.1).trans hlen)
    (hx.pos _) (ex_le_one hx hle) (esum_ge_one hx hG'.1) hG.2.2 hG'.2.2 (H.hE m m' hm hm' hle)

/-- One update. -/
theorem upd_good (H : SMHyp ex o u εE ηE ηm inR) {θ : ℝ} (hθ : 0 ≤ θ) {S : List ℝ}
    {st : Option (ℝ × ℝ)} {x : ℝ} (hG : Good ex θ S st) (hxR : inR x) (hSR : ∀ y ∈ S, inR y)
    (hlen : ((S ++ [x]).length : ℝ) ≤ N) :
    Good ex (rho u εE ηE ηm N * (1 + θ) - 1) (S ++ [x]) (upd o st x) := by
  have hx := H.hex
  have hN1 : (1 : ℝ) ≤ N := le_trans (by simp) hlen
  have h1 : Good ex θ [x] (some (x, 1)) := ⟨by simp, by simp, by simp [esum, hx.zero, hθ]⟩
  match st, hG with
  | none, hG =>
    subst hG
    exact good_mono hx (step_le H.hu H.hεE H.hηE H.hηm hN1 hθ) h1
  | some (m, s), hG =>
    obtain ⟨hm, hmax, hs⟩ := id hG
    by_cases hlt : m < x
    · simp only [upd, hlt, ite_true, Good, esum_append]
      exact ⟨by simp, List.forall_mem_append.2 ⟨fun y h => (hmax y h).trans hlt.le, h1.2.1⟩,
        rescale_good H hθ hG h1 hlt.le (hSR m hm) hxR (le_trans (by simp) hlen)⟩
    · have hle : x ≤ m := not_lt.1 hlt
      simp only [upd, hlt, ite_false, Good, esum_append]
      refine ⟨by simp [hm], List.forall_mem_append.2 ⟨hmax, by simpa using hle⟩, ?_⟩
      have hg := (hx.pos (x - m)).le
      rw [show esum ex m [x] = ex (x - m) by simp [esum]]
      refine plain_good H hθ hN1 (esum_ge_one hx hm) hg hs ?_
      by_cases hxm : x = m
      · subst hxm; simp [hx.zero]; linarith [H.hεE, H.hηE]
      · simp only [hxm, ite_false]
        linarith [H.hE x m hxR (hSR m hm) hle, mul_nonneg hθ hg]

/-- One merge. -/
theorem comb_good (H : SMHyp ex o u εE ηE ηm inR) {θ : ℝ} (hθ : 0 ≤ θ) {Sa Sb : List ℝ}
    {a b : Option (ℝ × ℝ)} (ha : Good ex θ Sa a) (hb : Good ex θ Sb b)
    (hR : ∀ y ∈ Sa ++ Sb, inR y) (hlen : ((Sa ++ Sb).length : ℝ) ≤ N) (hN1 : 1 ≤ N) :
    Good ex (rho u εE ηE ηm N * (1 + θ) - 1) (Sa ++ Sb) (comb o a b) := by
  have hx := H.hex
  have hθ' := step_le H.hu H.hεE H.hηE H.hηm hN1 hθ
  match a, b, ha, hb with
  | none, b, ha, hb =>
    simp only [Good] at ha; subst ha
    simpa [comb] using good_mono hx hθ' hb
  | some p, none, ha, hb =>
    simp only [Good] at hb; subst hb
    simpa [comb] using good_mono hx hθ' ha
  | some (ma, sa), some (mb, sb), ha, hb =>
    obtain ⟨hma, hmaxa, hsa⟩ := id ha
    obtain ⟨hmb, hmaxb, hsb⟩ := id hb
    have hRa : inR ma := hR ma (List.mem_append_left _ hma)
    have hRb : inR mb := hR mb (List.mem_append_right _ hmb)
    rcases lt_trichotomy ma mb with hlt | heq | hlt
    · simp only [comb, hlt.ne, hlt.not_gt, ite_false, Good, esum_append]
      exact ⟨List.mem_append_right _ hmb, List.forall_mem_append.2 ⟨fun y h => (hmaxa y h).trans hlt.le, hmaxb⟩,
        rescale_good H hθ ha hb hlt.le hRa hRb (le_trans (by simp) hlen)⟩
    · subst heq
      simp only [comb, ite_true, Good, esum_append]
      have hB := esum_nonneg hx ma Sb
      exact ⟨List.mem_append_left _ hma, List.forall_mem_append.2 ⟨hmaxa, hmaxb⟩,
        plain_good H hθ hN1 (esum_ge_one hx hma) hB hsa (by linarith [mul_nonneg H.hεE hB, H.hηE])⟩
    · simp only [comb, hlt.ne', hlt, ite_true, ite_false, Good, esum_append]
      rw [add_comm (esum ex ma Sa)]
      exact ⟨List.mem_append_left _ hma, List.forall_mem_append.2 ⟨hmaxa, fun y h => (hmaxb y h).trans hlt.le⟩,
        rescale_good H hθ hb ha hlt.le hRb hRa (le_trans (by simp) hlen)⟩

/-- A chain of updates, from any good state. -/
theorem chain_good (H : SMHyp ex o u εE ηE ηm inR) :
    ∀ (xs S : List ℝ) (st : Option (ℝ × ℝ)) (j : ℕ), Good ex (rho u εE ηE ηm N ^ j - 1) S st →
      (∀ y ∈ S ++ xs, inR y) → ((S ++ xs).length : ℝ) ≤ N →
      Good ex (rho u εE ηE ηm N ^ (j + xs.length) - 1) (S ++ xs) (xs.foldl (upd o) st)
  | [], S, st, j, hG, _, _ => by simpa using hG
  | x :: xs, S, st, j, hG, hR, hlen => by
    have hN0 : (0 : ℝ) ≤ N := le_trans (Nat.cast_nonneg _) hlen
    have hρ := rho_ge_one H.hu H.hεE H.hηE H.hηm hN0
    have hθ : 0 ≤ rho u εE ηE ηm N ^ j - 1 := by linarith [one_le_pow₀ (n := j) hρ]
    have k := upd_good H hθ hG (hR x (by simp)) (fun y hy => hR y (by simp [hy])) (le_trans (by simp) hlen)
    rw [show rho u εE ηE ηm N * (1 + (rho u εE ηE ηm N ^ j - 1)) - 1 = rho u εE ηE ηm N ^ (j + 1) - 1 by ring] at k
    simpa [add_assoc, add_comm 1] using
      chain_good H xs (S ++ [x]) (upd o st x) (j + 1) k (by simpa using hR) (by simpa using hlen)

/-- The state of any plan. -/
theorem plan_good (H : SMHyp ex o u εE ηE ηm inR) :
    ∀ P : Plan, (∀ y ∈ P.elems, inR y) → (P.elems.length : ℝ) ≤ N →
      Good ex (rho u εE ηE ηm N ^ P.height - 1) P.elems (fstate o P)
  | .chain xs, hR, hlen => by
    have := chain_good H xs [] none 0 (by simp [Good]) (by simpa using hR) (by simpa using hlen)
    simpa [fstate] using this
  | .node l r, hR, hlen => by
    have hx := H.hex
    have hN0 : (0 : ℝ) ≤ N := le_trans (Nat.cast_nonneg _) hlen
    have hρ := rho_ge_one H.hu H.hεE H.hηE H.hηm hN0
    have hl := plan_good H l (fun y hy => hR y (by simp [hy]))
      (le_trans (by simp) hlen)
    have hr := plan_good H r (fun y hy => hR y (by simp [hy]))
      (le_trans (by simp) hlen)
    have ml := sub_le_sub_right (pow_le_pow_right₀ hρ (le_max_left l.height r.height)) 1
    have mr := sub_le_sub_right (pow_le_pow_right₀ hρ (le_max_right l.height r.height)) 1
    -- a plan with no elements leaves N unconstrained; then both sides are empty and the merge exact
    by_cases hN1 : (1 : ℝ) ≤ N
    · have k := comb_good H (sub_nonneg.2 (one_le_pow₀ hρ)) (good_mono hx ml hl) (good_mono hx mr hr) hR hlen hN1
      rw [show ∀ q : ℝ, rho u εE ηE ηm N * (1 + (q - 1)) - 1 = q * rho u εE ηE ηm N - 1 by intro q; ring,
        ← pow_succ] at k
      simpa [fstate] using k
    · have hlen0 : (Plan.node l r).elems.length = 0 := by
        have : ((Plan.node l r).elems.length : ℝ) < 1 := lt_of_le_of_lt hlen (not_le.1 hN1)
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      obtain ⟨hl0, hr0⟩ : l.elems = [] ∧ r.elems = [] := by simpa using hlen0
      simp [fstate, good_nil (hl0 ▸ hl), good_nil (hr0 ▸ hr), comb, Good, hl0, hr0]

/-- The epilogue's output `mul (E x m) (rcp ŝ)` against the exact softmax `exp(x - m) / ∑`,
for a state good within `θ < 1`. `rcp` is the correctly rounded reciprocal. -/
theorem out_err (H : SMHyp ex o u εE ηE ηm inR) {mul : ℝ → ℝ → ℝ} {rcp : ℝ → ℝ}
    (hmul : RelMul u ηm mul) (hrcp : ∀ a, 0 < a → |rcp a - 1 / a| ≤ u / a)
    {θ m s x : ℝ} {S : List ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hG : Good ex θ S (some (m, s)))
    (hxS : x ∈ S) (hR : ∀ y ∈ S, inR y) :
    |mul (o.E x m) (rcp s) - ex (x - m) / esum ex m S| ≤
      ((1 + u) ^ 2 * (1 + εE) / (1 - θ) - 1) * (ex (x - m) / esum ex m S) +
      (1 + u) ^ 2 * ηE / (1 - θ) + ηm := by
  have hx := H.hex
  obtain ⟨hm, hmax, hs⟩ := hG
  set L := esum ex m S with hL
  set g := ex (x - m)
  have hL1 : 1 ≤ L := esum_ge_one hx hm
  have hL0 : 0 < L := by linarith
  have hg : 0 < g := hx.pos _
  have hu := H.hu
  have h1θ : 0 < 1 - θ := by linarith
  -- ŝ ≥ (1 - θ) L > 0
  have hs_lo : (1 - θ) * L ≤ s := by
    have := neg_abs_le (s - L)
    nlinarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  set r := rcp s
  set K := (1 + u) / (1 - θ) with hK
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ h1θ]; linarith
  -- |r - 1 / L| ≤ (K - 1) / L
  have hr : |r - 1 / L| ≤ (K - 1) / L := by
    have e1 : |r - 1 / s| ≤ u / s := hrcp s hs0
    have e2 : |1 / s - 1 / L| ≤ θ / s := by
      have : 1 / s - 1 / L = (L - s) / (s * L) := by field_simp
      rw [this, abs_div, abs_of_pos (show (0:ℝ) < s * L by positivity), abs_sub_comm]
      rw [div_le_div_iff₀ (by positivity) hs0]
      nlinarith [abs_nonneg (s - L)]
    have e3 : (u + θ) / s ≤ (K - 1) / L := by
      have : K - 1 = (u + θ) / (1 - θ) := by rw [hK]; field_simp; ring
      rw [this, div_div, div_le_div_iff₀ hs0 (by positivity)]
      nlinarith
    exact (abs_sub_le _ (1 / s) _).trans ((add_le_add e1 e2).trans (by rwa [← add_div]))
  have hrabs : |r| ≤ K / L := by
    have := abs_le_of_sub hr
    rw [abs_of_pos (by positivity : 0 < 1 / L), ← add_div] at this
    simpa using this
  have hE := H.hE x m (hR x hxS) (hR m hm) (hmax x hxS)
  set e := o.E x m
  set y := g / L with hy
  have hy0 : 0 ≤ y := by positivity
  -- the exact product's error
  have hp : |e * r - y| ≤ ((1 + εE) * K - 1) * y + K * ηE := by
    have eq : e * r - y = (e - g) * r + g * (r - 1 / L) := by rw [hy]; ring
    have b3 : ηE * K ≤ ηE * K * L := le_mul_of_one_le_right (mul_nonneg H.hηE (by linarith)) hL1
    have b4 : (εE * g + ηE) * (K / L) + g * ((K - 1) / L) = ((1 + εE) * K - 1) * y + ηE * K / L := by rw [hy]; ring
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le hE hrabs) (abs_mul_le (abs_of_pos hg).le hr)).trans ?_)
    rw [b4, mul_comm K]
    linarith [(div_le_iff₀ hL0).2 b3]
  have e5 : (1 + u) ^ 2 * (1 + εE) / (1 - θ) = (1 + u) * (1 + εE) * K := by rw [hK]; ring
  have e6 : (1 + u) ^ 2 * ηE / (1 - θ) = (1 + u) * K * ηE := by rw [hK]; ring
  rw [e5, e6]
  linarith [round_step hu (hmul e r) hp (abs_of_nonneg hy0).le]

/-- A final rounding (the conversion to a 16-bit output) on top of an earlier error. -/
theorem round_out {cv : ℝ → ℝ} {uo ηo κ α y z : ℝ} (huo : 0 ≤ uo) (hy : 0 ≤ y) (hκ : 0 ≤ κ)
    (hc : |cv z - z| ≤ uo * |z| + ηo) (hz : |z - y| ≤ κ * y + α) :
    |cv z - y| ≤ ((1 + uo) * (1 + κ) - 1) * y + (1 + uo) * α + ηo := by
  linarith [round_step huo hc hz (abs_of_nonneg hy).le]

end ErrBounds

end
