import ErrBounds.Welford

/-!
# One Welford update and one Chan merge, on values

`wupd_val` and `wcomb_val` carry the error bounds through one step; `ErrBounds.WelfordPlan`
assembles them along a plan.
-/

noncomputable section

namespace ErrBounds

variable {o : WOps} {p : WPar}

theorem abs_le_of_sub {a b e : ℝ} (h : |a - b| ≤ e) : |a| ≤ |b| + e := by
  have := abs_sub_abs_le_abs_sub a b; linarith

theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- One update of a state of `k ≥ 1` elements. -/
theorem wupd_val (H : WHyp o p) {k α β μ M x μh Mh : ℝ} (hk : 1 ≤ k) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hxμ : |x - μ| ≤ p.D) (hxμ' : |x - (μ + (x - μ) / (k + 1))| ≤ p.D)
    (hμ' : |μ + (x - μ) / (k + 1)| ≤ p.X)
    (hM' : |M + (x - μ) * (x - (μ + (x - μ) / (k + 1)))| ≤ (k + 1) * p.D ^ 2)
    (eμ : |μh - μ| ≤ α) (eM : |Mh - M| ≤ β) :
    |o.add μh (o.div (o.sub x μh) (k + 1)) - (μ + (x - μ) / (k + 1))| ≤ αU p k α ∧
    |o.ma (o.sub x μh) (o.sub x (o.add μh (o.div (o.sub x μh) (k + 1)))) Mh -
        (M + (x - μ) * (x - (μ + (x - μ) / (k + 1))))| ≤ βU p k α β := by
  have hu := H.hu; have hud := H.hud; have hη := H.hη; have hD := H.hD; have hX := H.hX
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  set μ' := μ + (x - μ) / (k + 1) with hμ'd
  set d := o.sub x μh
  set q := o.div d (k + 1)
  set μh' := o.add μh q
  -- the subtraction x - μ̂
  have hxh : |x - μh| ≤ p.D + α := by
    have : x - μh = (x - μ) - (μh - μ) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have r1 : |d - (x - μh)| ≤ p.u * (p.D + α) :=
    (H.sub x μh).trans (mul_le_mul_of_nonneg_left hxh hu)
  have hd : |d| ≤ (1 + p.u) * (p.D + α) := by have := abs_le_of_sub r1; nlinarith
  -- the division by k + 1
  have r2 : |q - d / (k + 1)| ≤ p.ud * (1 + p.u) * (p.D + α) / (k + 1) + p.η := by
    have h := H.div d (k + 1)
    have : |d / (k + 1)| ≤ (1 + p.u) * (p.D + α) / (k + 1) := by
      rw [abs_div, abs_of_pos hk1]; exact div_le_div_of_nonneg_right hd hk1.le
    calc |q - d / (k + 1)| ≤ p.ud * |d / (k + 1)| + p.η := h
      _ ≤ p.ud * ((1 + p.u) * (p.D + α) / (k + 1)) + p.η := by
        have := mul_le_mul_of_nonneg_left this hud; linarith
      _ = _ := by ring
  -- μ̂ + q against the new mean: the old error shrinks by k / (k + 1)
  set z := α * (k / (k + 1)) + (p.u * (p.D + α) + p.ud * (1 + p.u) * (p.D + α)) / (k + 1) + p.η with hz
  have hZ : |μh + q - μ'| ≤ z := by
    have e : μh + q - μ' = (μh - μ) * (k / (k + 1)) + (d - (x - μh)) / (k + 1) + (q - d / (k + 1)) := by
      rw [hμ'd]; field_simp; ring
    rw [e]
    have b1 : |(μh - μ) * (k / (k + 1))| ≤ α * (k / (k + 1)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ k / (k + 1))]
      exact mul_le_mul_of_nonneg_right eμ (by positivity)
    have b2 : |(d - (x - μh)) / (k + 1)| ≤ p.u * (p.D + α) / (k + 1) := by
      rw [abs_div, abs_of_pos hk1]; exact div_le_div_of_nonneg_right r1 hk1.le
    have e2 : z = α * (k / (k + 1)) + p.u * (p.D + α) / (k + 1) + (p.ud * (1 + p.u) * (p.D + α) / (k + 1) + p.η) := by
      rw [hz]; ring
    rw [e2]
    calc _ ≤ |(μh - μ) * (k / (k + 1)) + (d - (x - μh)) / (k + 1)| + |q - d / (k + 1)| := abs_add_le _ _
      _ ≤ |(μh - μ) * (k / (k + 1))| + |(d - (x - μh)) / (k + 1)| + |q - d / (k + 1)| := by
        linarith [abs_add_le ((μh - μ) * (k / (k + 1))) ((d - (x - μh)) / (k + 1))]
      _ ≤ _ := by linarith
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have r3 : |μh' - (μh + q)| ≤ p.u * (p.X + z) := by
    have h := H.add μh q
    have : |μh + q| ≤ p.X + z := by have := abs_le_of_sub hZ; linarith
    exact h.trans (mul_le_mul_of_nonneg_left this hu)
  have hA : |μh' - μ'| ≤ αU p k α := by
    have : αU p k α = z + p.u * (p.X + z) := by unfold αU; rw [hz]; ring
    rw [this]
    calc _ ≤ |μh' - (μh + q)| + |μh + q - μ'| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  refine ⟨hA, ?_⟩
  -- M
  set α' := αU p k α
  have hα' : 0 ≤ α' := (abs_nonneg _).trans hA
  set t := o.sub x μh'
  have hxh' : |x - μh'| ≤ p.D + α' := by
    have : x - μh' = (x - μ') - (μh' - μ') := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have r4 : |t - (x - μh')| ≤ p.u * (p.D + α') := (H.sub x μh').trans (mul_le_mul_of_nonneg_left hxh' hu)
  set et := α' + p.u * (p.D + α')
  have het : |t - (x - μ')| ≤ et := by
    have : t - (x - μ') = (t - (x - μh')) - (μh' - μ') := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  set ed := α + p.u * (p.D + α)
  have hed : |d - (x - μ)| ≤ ed := by
    have : d - (x - μ) = (d - (x - μh)) - (μh - μ) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have ht : |t| ≤ p.D + et := by have := abs_le_of_sub het; linarith
  set ep := ed * (p.D + et) + p.D * et
  have hp : |d * t - (x - μ) * (x - μ')| ≤ ep := by
    have : d * t - (x - μ) * (x - μ') = (d - (x - μ)) * t + (x - μ) * (t - (x - μ')) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith [abs_mul_le hed ht, abs_mul_le hxμ het])
  have hdt : |d * t| ≤ p.D ^ 2 + ep := by
    have := abs_le_of_sub hp
    have h2 : |(x - μ) * (x - μ')| ≤ p.D * p.D := abs_mul_le hxμ hxμ'
    nlinarith
  have hsum : |d * t + Mh - (M + (x - μ) * (x - μ'))| ≤ ep + β := by
    have : d * t + Mh - (M + (x - μ) * (x - μ')) = (d * t - (x - μ) * (x - μ')) + (Mh - M) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have hsabs : |d * t + Mh| ≤ (k + 1) * p.D ^ 2 + ep + β := by have := abs_le_of_sub hsum; linarith
  have hm := H.ma d t Mh
  have t1 : p.u * |d * t + Mh| ≤ p.u * ((k + 1) * p.D ^ 2 + ep + β) := mul_le_mul_of_nonneg_left hsabs hu
  have t2 : p.u * (1 + p.u) * |d * t| ≤ p.u * (1 + p.u) * (p.D ^ 2 + ep) :=
    mul_le_mul_of_nonneg_left hdt (by positivity)
  have : βU p k α β = ep + β + p.u * ((k + 1) * p.D ^ 2 + ep + β) + p.u * (1 + p.u) * (p.D ^ 2 + ep) + p.η := rfl
  rw [this]
  calc _ ≤ |o.ma d t Mh - (d * t + Mh)| + |d * t + Mh - (M + (x - μ) * (x - μ'))| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- One merge of states of `ka, kb ≥ 1` elements, whose means are both within `α`. -/
theorem wcomb_val (H : WHyp o p) {ka kb α βa βb μa μb Ma Mb μha μhb Mha Mhb : ℝ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hα : 0 ≤ α) (hβa : 0 ≤ βa) (hβb : 0 ≤ βb)
    (hδ : |μb - μa| ≤ p.D) (hμ : |μa + (μb - μa) * (kb / (ka + kb))| ≤ p.X)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hMab : Ma + Mb ≤ (ka + kb) * p.D ^ 2)
    (hM : |Ma + Mb + (μb - μa) * (μb - μa) * ka * (kb / (ka + kb))| ≤ (ka + kb) * p.D ^ 2)
    (ea : |μha - μa| ≤ α) (eb : |μhb - μb| ≤ α) (eMa : |Mha - Ma| ≤ βa) (eMb : |Mhb - Mb| ≤ βb) :
    |o.ma (o.sub μhb μha) (o.div kb (ka + kb)) μha - (μa + (μb - μa) * (kb / (ka + kb)))| ≤ αC p α ∧
    |o.ma (o.mul (o.mul (o.sub μhb μha) (o.sub μhb μha)) ka) (o.div kb (ka + kb)) (o.add Mha Mhb) -
        (Ma + Mb + (μb - μa) * (μb - μa) * ka * (kb / (ka + kb)))| ≤ βC p ka kb α βa βb := by
  have hu := H.hu; have hud := H.hud; have hη := H.hη; have hD := H.hD; have hX := H.hX
  have hk : (0 : ℝ) < ka + kb := by linarith
  set w := kb / (ka + kb) with hwd
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by rw [hwd, div_le_one hk]; linarith
  set δ := μb - μa
  set δh := o.sub μhb μha
  set wh := o.div kb (ka + kb)
  set g := wgt p with hg
  have hg0 : 0 ≤ g := by rw [hg]; unfold wgt; positivity
  have hwh : |wh - w| ≤ g := by
    have h := H.div kb (ka + kb)
    rw [← hwd, abs_of_nonneg hw0] at h
    rw [hg]; unfold wgt; nlinarith
  have hwa : |wh| ≤ w + g := by have := abs_le_of_sub hwh; rwa [abs_of_nonneg hw0] at this
  have hwa1 : |wh| ≤ 1 + g := by linarith
  have h1w : |1 - wh| ≤ 1 - w + g := by
    have : 1 - wh = (1 - w) - (wh - w) := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (by linarith)]; linarith
  -- the subtraction of the means
  have hhab : |μhb - μha| ≤ p.D + 2 * α := by
    have : μhb - μha = δ + (μhb - μb) - (μha - μa) := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; linarith [abs_add_le δ (μhb - μb)]
  have r1 : |δh - (μhb - μha)| ≤ p.u * (p.D + 2 * α) := (H.sub μhb μha).trans (mul_le_mul_of_nonneg_left hhab hu)
  set eδ := 2 * α + p.u * (p.D + 2 * α)
  have heδ : |δh - δ| ≤ eδ := by
    have : δh - δ = (δh - (μhb - μha)) + (μhb - μb) - (μha - μa) := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; linarith [abs_add_le (δh - (μhb - μha)) (μhb - μb)]
  have hδh : |δh| ≤ p.D + eδ := by have := abs_le_of_sub heδ; linarith
  -- the mean
  set z := α * (1 + 2 * g) + p.u * (p.D + 2 * α) * (1 + g) + p.D * g
  have hZ : |δh * wh + μha - (μa + δ * w)| ≤ z := by
    have e : δh * wh + μha - (μa + δ * w) =
        (μha - μa) * (1 - wh) + (μhb - μb) * wh + (δh - (μhb - μha)) * wh + δ * (wh - w) := by ring
    rw [e]
    have b1 := abs_mul_le ea h1w
    have b2 := abs_mul_le eb hwa
    have b3 := abs_mul_le r1 hwa1
    have b4 := abs_mul_le hδ hwh
    have s1 := abs_add_le ((μha - μa) * (1 - wh)) ((μhb - μb) * wh)
    have s2 := abs_add_le ((μha - μa) * (1 - wh) + (μhb - μb) * wh) ((δh - (μhb - μha)) * wh)
    have s3 := abs_add_le ((μha - μa) * (1 - wh) + (μhb - μb) * wh + (δh - (μhb - μha)) * wh) (δ * (wh - w))
    have : α * (1 - w + g) + α * (w + g) = α * (1 + 2 * g) := by ring
    linarith
  have hz0 : 0 ≤ z := by positivity
  have hmμ := H.ma δh wh μha
  have hA1 : |δh * wh + μha| ≤ p.X + z := by have := abs_le_of_sub hZ; linarith
  have hA2 : |δh * wh| ≤ (p.D + eδ) * (1 + g) := abs_mul_le hδh hwa1
  have t1 : p.u * |δh * wh + μha| ≤ p.u * (p.X + z) := mul_le_mul_of_nonneg_left hA1 hu
  have t2 : p.u * (1 + p.u) * |δh * wh| ≤ p.u * (1 + p.u) * ((p.D + eδ) * (1 + g)) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  constructor
  · have : αC p α = z + p.u * (p.X + z) + p.u * (1 + p.u) * (p.D + eδ) * (1 + g) + p.η := by
      unfold αC; rw [hg]
    rw [this]
    have e5 : p.u * (1 + p.u) * ((p.D + eδ) * (1 + g)) = p.u * (1 + p.u) * (p.D + eδ) * (1 + g) := by ring
    calc _ ≤ |o.ma δh wh μha - (δh * wh + μha)| + |δh * wh + μha - (μa + δ * w)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  -- M
  have hδδ : |δ * δ| ≤ p.D ^ 2 := by have := abs_mul_le hδ hδ; nlinarith
  set m1 := o.mul δh δh
  set e1 := eδ * (2 * p.D + eδ) + p.u * (p.D + eδ) ^ 2 + p.η
  have he1 : |m1 - δ * δ| ≤ e1 := by
    have h := H.mul δh δh
    have a1 : |δh * δh| ≤ (p.D + eδ) ^ 2 := by have := abs_mul_le hδh hδh; nlinarith
    have a2 : |δh * δh - δ * δ| ≤ eδ * (2 * p.D + eδ) := by
      have : δh * δh - δ * δ = (δh - δ) * (δh + δ) := by ring
      rw [this]
      have : |δh + δ| ≤ 2 * p.D + eδ := (abs_add_le _ _).trans (by linarith)
      exact abs_mul_le heδ this
    have a3 : p.u * |δh * δh| ≤ p.u * (p.D + eδ) ^ 2 := mul_le_mul_of_nonneg_left a1 hu
    calc _ ≤ |m1 - δh * δh| + |δh * δh - δ * δ| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hm1 : |m1| ≤ p.D ^ 2 + e1 := by have := abs_le_of_sub he1; linarith
  set ph := o.mul m1 ka
  set e2 := ka * e1 + p.u * ka * (p.D ^ 2 + e1) + p.η
  have hka0 : (0 : ℝ) ≤ ka := by linarith
  have he2 : |ph - δ * δ * ka| ≤ e2 := by
    have h := H.mul m1 ka
    have a1 : |m1 * ka| ≤ (p.D ^ 2 + e1) * ka := by rw [abs_mul, abs_of_nonneg hka0]; exact mul_le_mul_of_nonneg_right hm1 hka0
    have a2 : |m1 * ka - δ * δ * ka| ≤ ka * e1 := by
      have : m1 * ka - δ * δ * ka = (m1 - δ * δ) * ka := by ring
      rw [this, abs_mul, abs_of_nonneg hka0]; nlinarith
    have a3 : p.u * |m1 * ka| ≤ p.u * ((p.D ^ 2 + e1) * ka) := mul_le_mul_of_nonneg_left a1 hu
    calc _ ≤ |ph - m1 * ka| + |m1 * ka - δ * δ * ka| := abs_sub_le _ _ _
      _ ≤ _ := by nlinarith
  set e3 := e2 * (1 + g) + p.D ^ 2 * ka * g
  have hP0 : |δ * δ * ka| ≤ p.D ^ 2 * ka := by rw [abs_mul, abs_of_nonneg hka0]; exact mul_le_mul_of_nonneg_right hδδ hka0
  have he3 : |ph * wh - δ * δ * ka * w| ≤ e3 := by
    have : ph * wh - δ * δ * ka * w = (ph - δ * δ * ka) * wh + δ * δ * ka * (wh - w) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith [abs_mul_le he2 hwa1, abs_mul_le hP0 hwh])
  set Sh := o.add Mha Mhb
  set e4 := βa + βb + p.u * ((ka + kb) * p.D ^ 2 + βa + βb)
  have he4 : |Sh - (Ma + Mb)| ≤ e4 := by
    have h := H.add Mha Mhb
    have a1 : |Mha + Mhb - (Ma + Mb)| ≤ βa + βb := by
      have : Mha + Mhb - (Ma + Mb) = (Mha - Ma) + (Mhb - Mb) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have a2 : |Mha + Mhb| ≤ (ka + kb) * p.D ^ 2 + βa + βb := by
      have := abs_le_of_sub a1; rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Ma + Mb)] at this; linarith
    have a3 : p.u * |Mha + Mhb| ≤ p.u * ((ka + kb) * p.D ^ 2 + βa + βb) := mul_le_mul_of_nonneg_left a2 hu
    calc _ ≤ |Sh - (Mha + Mhb)| + |Mha + Mhb - (Ma + Mb)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  set Mx := Ma + Mb + δ * δ * ka * w
  have hS : |ph * wh + Sh - Mx| ≤ e3 + e4 := by
    have : ph * wh + Sh - Mx = (ph * wh - δ * δ * ka * w) + (Sh - (Ma + Mb)) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have hSa : |ph * wh + Sh| ≤ (ka + kb) * p.D ^ 2 + e3 + e4 := by have := abs_le_of_sub hS; linarith
  have hPa : |ph * wh| ≤ (ka + kb) * p.D ^ 2 + e3 := by
    have k1 := abs_le_of_sub he3
    have k2 : |δ * δ * ka * w| ≤ p.D ^ 2 * ka := by
      rw [abs_mul, abs_of_nonneg hw0]
      have := mul_le_mul hP0 hw1 hw0 (by positivity)
      linarith
    have k3 : p.D ^ 2 * ka ≤ (ka + kb) * p.D ^ 2 := by
      have : 0 ≤ kb * p.D ^ 2 := by positivity
      linarith
    linarith
  have hmM := H.ma ph wh Sh
  have t3 : p.u * |ph * wh + Sh| ≤ p.u * ((ka + kb) * p.D ^ 2 + e3 + e4) := mul_le_mul_of_nonneg_left hSa hu
  have t4 : p.u * (1 + p.u) * |ph * wh| ≤ p.u * (1 + p.u) * ((ka + kb) * p.D ^ 2 + e3) :=
    mul_le_mul_of_nonneg_left hPa (by positivity)
  have : βC p ka kb α βa βb = e3 + e4 + p.u * ((ka + kb) * p.D ^ 2 + e3 + e4) +
      p.u * (1 + p.u) * ((ka + kb) * p.D ^ 2 + e3) + p.η := rfl
  rw [this]
  calc _ ≤ |o.ma ph wh Sh - (ph * wh + Sh)| + |ph * wh + Sh - Mx| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end ErrBounds

end
