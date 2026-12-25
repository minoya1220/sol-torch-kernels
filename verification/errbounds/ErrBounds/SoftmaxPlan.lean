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

/-- One update. -/
theorem upd_good (H : SMHyp ex o u εE ηE ηm inR) {θ : ℝ} (hθ : 0 ≤ θ) {S : List ℝ}
    {st : Option (ℝ × ℝ)} {x : ℝ} (hG : Good ex θ S st) (hxR : inR x) (hSR : ∀ y ∈ S, inR y)
    (hlen : ((S ++ [x]).length : ℝ) ≤ N) :
    Good ex (rho u εE ηE ηm N * (1 + θ) - 1) (S ++ [x]) (upd o st x) := by
  have hx := H.hex
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ ((S ++ [x]).length : ℝ) := by simp
    linarith
  have hθ' := step_le H.hu H.hεE H.hηE H.hηm hN1 hθ
  match st, hG with
  | none, hG =>
    simp only [Good] at hG
    subst hG
    simp only [upd, Good, List.nil_append, List.mem_singleton, forall_eq, le_refl, true_and]
    simp [esum, hx.zero]
    linarith
  | some (m, s), ⟨hm, hmax, hs⟩ =>
    have hmR := hSR m hm
    have hSN : esum ex m S ≤ N := by
      have := esum_le_length hx hmax
      have : (S.length : ℝ) ≤ ((S ++ [x]).length : ℝ) := by simp
      linarith
    by_cases hlt : m < x
    · simp only [upd, hlt, if_true, Good]
      refine ⟨by simp, fun y hy => ?_, ?_⟩
      · rcases List.mem_append.1 hy with h | h
        · linarith [hmax y h]
        · simp at h; linarith
      · have e : esum ex x (S ++ [x]) = esum ex m S * ex (m - x) + 1 := by
          simp only [esum, lsum_append, lsum_cons, lsum_nil, sub_self, hx.zero, add_zero]
          have := esum_shift hx m x S
          simp only [esum] at this
          rw [this]
        rw [e]
        exact rescale_add H.hu H.hεE H.hηE H.hηm H.hma hθ (esum_nonneg hx m S) hSN (hx.pos _)
          (ex_le_one hx hlt.le) le_rfl hs (by simp; positivity) (H.hE m x hmR hxR hlt.le)
    · have hle : x ≤ m := not_lt.1 hlt
      simp only [upd, hlt, if_false, Good]
      refine ⟨by simp [hm], fun y hy => ?_, ?_⟩
      · rcases List.mem_append.1 hy with h | h
        · exact hmax y h
        · simp at h; linarith
      · have e : esum ex m (S ++ [x]) = esum ex m S + ex (x - m) := by
          simp [esum]
        rw [e]
        have hX1 := esum_ge_one hx hm
        have eY : |(if x = m then 1 else o.E x m) - ex (x - m)| ≤ εE * ex (x - m) + ηE := by
          by_cases hxm : x = m
          · subst hxm; simp [hx.zero]; nlinarith [H.hεE, H.hηE]
          · simp only [hxm, if_false]; exact H.hE x m hxR hmR hle
        have k := plain_add H.hu H.hadd (α := θ + εE) (β₁ := 0) (β₂ := ηE) (esum_nonneg hx m S)
          (hx.pos _).le (by linarith [(hx.pos (x - m)).le]) (by linarith [H.hεE]) le_rfl H.hηE
          (by nlinarith [esum_nonneg hx m S, H.hεE]) (by nlinarith [hx.pos (x - m), hθ])
        refine k.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [(hx.pos (x - m)).le]))
        unfold rho
        have h1 := one_le_pow_of_nonneg H.hu 2
        have hu := H.hu; have hε := H.hεE; have hη := H.hηE; have hηm := H.hηm
        have k1 : 1 + (θ + εE) + 0 + ηE ≤ (1 + θ) * (1 + εE + N * ηE + ηm) := by
          have : ηE ≤ N * ηE := le_mul_of_one_le_left hη hN1
          have : 0 ≤ θ * (εE + N * ηE + ηm) := mul_nonneg hθ (by positivity)
          nlinarith
        have k2 : (1 + u) ≤ (1 + u) ^ 2 := by nlinarith
        have k3 : 0 ≤ 1 + (θ + εE) + 0 + ηE := by linarith
        nlinarith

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
  | some (ma, sa), some (mb, sb), ⟨hma, hmaxa, hsa⟩, ⟨hmb, hmaxb, hsb⟩ =>
    have lenA : esum ex ma Sa ≤ N := by
      have := esum_le_length hx hmaxa
      have : (Sa.length : ℝ) ≤ ((Sa ++ Sb).length : ℝ) := by simp
      linarith
    have lenB : esum ex mb Sb ≤ N := by
      have := esum_le_length hx hmaxb
      have : (Sb.length : ℝ) ≤ ((Sa ++ Sb).length : ℝ) := by simp
      linarith
    have hRa : inR ma := hR ma (List.mem_append_left _ hma)
    have hRb : inR mb := hR mb (List.mem_append_right _ hmb)
    by_cases heq : ma = mb
    · subst heq
      simp only [comb, if_true, Good]
      refine ⟨List.mem_append_left _ hma, fun y hy => ?_, ?_⟩
      · rcases List.mem_append.1 hy with h | h
        · exact hmaxa y h
        · exact hmaxb y h
      · have e : esum ex ma (Sa ++ Sb) = esum ex ma Sa + esum ex ma Sb := by simp [esum]
        rw [e]
        have hX1 := esum_ge_one hx hma
        have k := plain_add H.hu H.hadd (α := θ) (β₁ := 0) (β₂ := 0) (esum_nonneg hx ma Sa)
          (esum_nonneg hx ma Sb) (by linarith [esum_nonneg hx ma Sb]) hθ le_rfl le_rfl
          (by linarith) (by linarith)
        refine k.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [esum_nonneg hx ma Sb]))
        unfold rho
        have h1 := one_le_pow_of_nonneg H.hu 2
        have hu := H.hu; have hε := H.hεE; have hη := H.hηE; have hηm := H.hηm
        have k1 : 1 + θ + 0 + 0 ≤ (1 + θ) * (1 + εE + N * ηE + ηm) := by
          have : 0 ≤ N * ηE := by nlinarith
          have : 0 ≤ (1 + θ) * (εE + N * ηE + ηm) := mul_nonneg (by linarith) (by positivity)
          nlinarith
        have k2 : (1 + u) ≤ (1 + u) ^ 2 := by nlinarith
        nlinarith
    · by_cases hlt : mb < ma
      · simp only [comb, heq, hlt, if_true, if_false, Good]
        refine ⟨List.mem_append_left _ hma, fun y hy => ?_, ?_⟩
        · rcases List.mem_append.1 hy with h | h
          · exact hmaxa y h
          · linarith [hmaxb y h]
        · have e : esum ex ma (Sa ++ Sb) = esum ex mb Sb * ex (mb - ma) + esum ex ma Sa := by
            have := esum_shift hx mb ma Sb
            simp only [esum, lsum_append] at this ⊢
            rw [this]; ring
          rw [e]
          exact rescale_add H.hu H.hεE H.hηE H.hηm H.hma hθ (esum_nonneg hx mb Sb) lenB (hx.pos _)
            (ex_le_one hx hlt.le) (esum_ge_one hx hma) hsb hsa (H.hE mb ma hRb hRa hlt.le)
      · have hlt' : ma < mb := lt_of_le_of_ne (not_lt.1 hlt) heq
        simp only [comb, heq, hlt, if_false, Good]
        refine ⟨List.mem_append_right _ hmb, fun y hy => ?_, ?_⟩
        · rcases List.mem_append.1 hy with h | h
          · linarith [hmaxa y h]
          · exact hmaxb y h
        · have e : esum ex mb (Sa ++ Sb) = esum ex ma Sa * ex (ma - mb) + esum ex mb Sb := by
            have := esum_shift hx ma mb Sa
            simp only [esum, lsum_append] at this ⊢
            rw [this]
          rw [e]
          exact rescale_add H.hu H.hεE H.hηE H.hηm H.hma hθ (esum_nonneg hx ma Sa) lenA (hx.pos _)
            (ex_le_one hx hlt'.le) (esum_ge_one hx hmb) hsa hsb (H.hE ma mb hRa hRb hlt'.le)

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
    have hl1 : ((S ++ [x]).length : ℝ) ≤ N := by
      have : ((S ++ [x]).length : ℝ) ≤ ((S ++ x :: xs).length : ℝ) := by simp
      linarith
    have k := upd_good H hθ hG (hR x (by simp)) (fun y hy => hR y (by simp [hy])) hl1
    have e1 : rho u εE ηE ηm N * (1 + (rho u εE ηE ηm N ^ j - 1)) - 1 = rho u εE ηE ηm N ^ (j + 1) - 1 := by
      ring
    rw [e1] at k
    have := chain_good H xs (S ++ [x]) (upd o st x) (j + 1) k (by simpa using hR) (by simpa using hlen)
    simp only [List.foldl_cons, List.append_assoc, List.singleton_append, List.length_cons] at this ⊢
    have e2 : j + 1 + xs.length = j + (xs.length + 1) := by omega
    rwa [e2] at this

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
    set h := max l.height r.height
    have ml : rho u εE ηE ηm N ^ l.height - 1 ≤ rho u εE ηE ηm N ^ h - 1 := by
      linarith [pow_le_pow_right₀ hρ (le_max_left l.height r.height)]
    have mr : rho u εE ηE ηm N ^ r.height - 1 ≤ rho u εE ηE ηm N ^ h - 1 := by
      linarith [pow_le_pow_right₀ hρ (le_max_right l.height r.height)]
    have hθ : 0 ≤ rho u εE ηE ηm N ^ h - 1 := by linarith [one_le_pow₀ (n := h) hρ]
    -- a plan with no elements leaves N unconstrained; then both sides are empty and the merge exact
    by_cases hN1 : (1 : ℝ) ≤ N
    · have k := comb_good H hθ (good_mono hx ml hl) (good_mono hx mr hr) hR hlen hN1
      have e1 : rho u εE ηE ηm N * (1 + (rho u εE ηE ηm N ^ h - 1)) - 1 = rho u εE ηE ηm N ^ (h + 1) - 1 := by
        ring
      rw [e1] at k
      simpa [fstate] using k
    · have hlen0 : (Plan.node l r).elems.length = 0 := by
        have : ((Plan.node l r).elems.length : ℝ) < 1 := lt_of_le_of_lt hlen (not_le.1 hN1)
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
      have hl0 : l.elems = [] := by simp at hlen0; exact hlen0.1
      have hr0 : r.elems = [] := by simp at hlen0; exact hlen0.2
      have el : fstate o l = none := good_nil (hl0 ▸ hl)
      have er : fstate o r = none := good_nil (hr0 ▸ hr)
      simp [fstate, el, er, comb, Good, hl0, hr0]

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
    calc |r - 1 / L| = |(r - 1 / s) + (1 / s - 1 / L)| := by ring_nf
      _ ≤ |r - 1 / s| + |1 / s - 1 / L| := abs_add_le _ _
      _ ≤ u / s + θ / s := by linarith
      _ = (u + θ) / s := by ring
      _ ≤ _ := e3
  have hrabs : |r| ≤ K / L := by
    have : |r| ≤ |1 / L| + |r - 1 / L| := by
      calc |r| = |1 / L + (r - 1 / L)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos (show (0:ℝ) < 1 / L by positivity)] at this
    calc |r| ≤ 1 / L + (K - 1) / L := by linarith
      _ = K / L := by ring
  have hE := H.hE x m (hR x hxS) (hR m hm) (hmax x hxS)
  set e := o.E x m
  set y := g / L with hy
  have hy0 : 0 ≤ y := by positivity
  -- the exact product's error
  have hp : |e * r - y| ≤ ((1 + εE) * K - 1) * y + K * ηE := by
    have eq : e * r - y = (e - g) * r + g * (r - 1 / L) := by rw [hy]; ring
    have b1 : |(e - g) * r| ≤ (εE * g + ηE) * (K / L) := by
      rw [abs_mul]; exact mul_le_mul hE hrabs (abs_nonneg _) (by nlinarith [H.hεE, H.hηE])
    have b2 : |g * (r - 1 / L)| ≤ g * ((K - 1) / L) := by
      rw [abs_mul, abs_of_pos hg]; exact mul_le_mul_of_nonneg_left hr hg.le
    have b3 : ηE * (K / L) ≤ K * ηE := by
      have h0 : 0 ≤ ηE * K := mul_nonneg H.hηE (by linarith)
      rw [mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    have b4 : (εE * g) * (K / L) + g * ((K - 1) / L) = ((1 + εE) * K - 1) * y := by rw [hy]; ring
    rw [eq]
    calc _ ≤ |(e - g) * r| + |g * (r - 1 / L)| := abs_add_le _ _
      _ ≤ (εE * g + ηE) * (K / L) + g * ((K - 1) / L) := by linarith
      _ = (εE * g) * (K / L) + g * ((K - 1) / L) + ηE * (K / L) := by ring
      _ ≤ _ := by linarith
  have hm := hmul e r
  have hpa : |e * r| ≤ (1 + εE) * K * y + K * ηE := by
    have : |e * r| ≤ |y| + |e * r - y| := by
      calc |e * r| = |y + (e * r - y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hy0] at this
    linarith
  have t : |mul e r - y| ≤ |mul e r - e * r| + |e * r - y| := by
    calc _ = |(mul e r - e * r) + (e * r - y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have t1 : u * |e * r| ≤ u * ((1 + εE) * K * y + K * ηE) := mul_le_mul_of_nonneg_left hpa hu
  have eK : (1 + u) ^ 2 * (1 + εE) / (1 - θ) = (1 + u) * (1 + εE) * K := by rw [hK]; ring
  have eK2 : (1 + u) ^ 2 * ηE / (1 - θ) = (1 + u) * K * ηE := by rw [hK]; ring
  rw [eK, eK2]
  have e5 : ((1 + u) * (1 + εE) * K - 1) * y + (1 + u) * K * ηE + ηm =
      u * ((1 + εE) * K * y + K * ηE) + ηm + (((1 + εE) * K - 1) * y + K * ηE) := by ring
  rw [e5]
  linarith

/-- A final rounding (the conversion to a 16-bit output) on top of an earlier error. -/
theorem round_out {cv : ℝ → ℝ} {uo ηo κ α y z : ℝ} (huo : 0 ≤ uo) (hy : 0 ≤ y) (hκ : 0 ≤ κ)
    (hc : |cv z - z| ≤ uo * |z| + ηo) (hz : |z - y| ≤ κ * y + α) :
    |cv z - y| ≤ ((1 + uo) * (1 + κ) - 1) * y + (1 + uo) * α + ηo := by
  have hza : |z| ≤ y + κ * y + α := by
    have : |z| ≤ |y| + |z - y| := by
      calc |z| = |y + (z - y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hy] at this; linarith
  have t : |cv z - y| ≤ |cv z - z| + |z - y| := by
    calc _ = |(cv z - z) + (z - y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have t1 : uo * |z| ≤ uo * (y + κ * y + α) := mul_le_mul_of_nonneg_left hza huo
  have e : ((1 + uo) * (1 + κ) - 1) * y + (1 + uo) * α + ηo = uo * (y + κ * y + α) + ηo + (κ * y + α) := by ring
  rw [e]; linarith

end ErrBounds

end
