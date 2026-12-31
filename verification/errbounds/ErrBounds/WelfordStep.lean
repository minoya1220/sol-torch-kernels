import ErrBounds.Welford

/-!
# One Welford update and one Chan merge, on values

`wupd_val` and `wcomb_val` carry the error bounds through one step; `ErrBounds.WelfordPlan`
assembles them along a plan.
-/

noncomputable section

namespace ErrBounds

variable {o : WOps} {p : WPar}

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
  -- the subtraction x - μ̂
  have r1 : |d - (x - μh)| ≤ p.u * (p.D + α) :=
    (H.sub x μh).trans (mul_le_mul_of_nonneg_left (by tri [hxμ, eμ]) hu)
  have hd : |d| ≤ (1 + p.u) * (p.D + α) := by tri [r1, hxμ, eμ]
  -- the division by k + 1
  have r2 : |q - d / (k + 1)| ≤ p.ud * (1 + p.u) * (p.D + α) / (k + 1) + p.η := by
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hk1.le) hud
    rw [← abs_of_pos hk1, ← abs_div, abs_of_pos hk1] at this
    exact (H.div d (k + 1)).trans (by rw [mul_assoc, mul_div_assoc]; linarith)
  -- μ̂ + q against the new mean: the old error shrinks by k / (k + 1)
  set z := α * (k / (k + 1)) + (p.u * (p.D + α) + p.ud * (1 + p.u) * (p.D + α)) / (k + 1) + p.η with hz
  have hZ : |μh + q - μ'| ≤ z := by
    have e : μh + q - μ' = (μh - μ) * (k / (k + 1)) + (d - (x - μh)) / (k + 1) + (q - d / (k + 1)) := by
      rw [hμ'd]; field_simp; ring
    have b1 := abs_mul_le eμ (abs_of_nonneg (by positivity : 0 ≤ k / (k + 1))).le
    have b2 : |(d - (x - μh)) / (k + 1)| ≤ p.u * (p.D + α) / (k + 1) := by
      rw [abs_div, abs_of_pos hk1]; exact div_le_div_of_nonneg_right r1 hk1.le
    rw [e, hz, add_div]
    tri [b1, b2, r2]
  have hA : |o.add μh q - μ'| ≤ αU p k α := by
    unfold αU; rw [← hz]; linarith [round_step (η := 0) hu (by simpa using H.add μh q) hZ hμ']
  refine ⟨hA, ?_⟩
  -- M
  set μh' := o.add μh q
  set α' := αU p k α
  set t := o.sub x μh'
  set et := α' + p.u * (p.D + α')
  have het : |t - (x - μ')| ≤ et := by
    tri [(H.sub x μh').trans (mul_le_mul_of_nonneg_left (by tri [hxμ', hA] : |x - μh'| ≤ p.D + α') hu), hA]
  set ed := α + p.u * (p.D + α)
  have hed : |d - (x - μ)| ≤ ed := by tri [r1, eμ]
  set ep := ed * (p.D + et) + p.D * et
  have hp : |d * t - (x - μ) * (x - μ')| ≤ ep := by
    tri [abs_mul_le hed (by tri [het, hxμ'] : |t| ≤ p.D + et), abs_mul_le hxμ het]
  have hdt : |d * t| ≤ p.D ^ 2 + ep := by tri [hp, abs_mul_le hxμ hxμ']
  have hsum : |d * t + Mh - (M + (x - μ) * (x - μ'))| ≤ ep + β := by tri [hp, eM]
  have t2 : p.u * (1 + p.u) * |d * t| ≤ p.u * (1 + p.u) * (p.D ^ 2 + ep) :=
    mul_le_mul_of_nonneg_left hdt (by positivity)
  have := round_step (η := p.u * (1 + p.u) * |d * t| + p.η) hu (by linarith [H.ma d t Mh]) hsum hM'
  change _ ≤ ep + β + p.u * ((k + 1) * p.D ^ 2 + ep + β) + p.u * (1 + p.u) * (p.D ^ 2 + ep) + p.η
  linarith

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
  have hwa : |wh| ≤ w + g := by simpa [abs_of_nonneg hw0] using abs_le_of_sub hwh
  have hwa1 : |wh| ≤ 1 + g := by linarith
  have h1w : |1 - wh| ≤ 1 - w + g := by tri [hwh]
  -- the subtraction of the means
  have r1 : |δh - (μhb - μha)| ≤ p.u * (p.D + 2 * α) :=
    (H.sub μhb μha).trans (mul_le_mul_of_nonneg_left (by tri [hδ, ea, eb]) hu)
  set eδ := 2 * α + p.u * (p.D + 2 * α)
  have heδ : |δh - δ| ≤ eδ := by tri [r1, ea, eb]
  have hδh : |δh| ≤ p.D + eδ := by tri [heδ, hδ]
  -- the mean
  set z := α * (1 + 2 * g) + p.u * (p.D + 2 * α) * (1 + g) + p.D * g
  have hZ : |δh * wh + μha - (μa + δ * w)| ≤ z := by
    tri [abs_mul_le ea h1w, abs_mul_le eb hwa, abs_mul_le r1 hwa1, abs_mul_le hδ hwh]
  have t2 : p.u * (1 + p.u) * |δh * wh| ≤ p.u * (1 + p.u) * ((p.D + eδ) * (1 + g)) :=
    mul_le_mul_of_nonneg_left (abs_mul_le hδh hwa1) (by positivity)
  constructor
  · have := round_step (η := p.u * (1 + p.u) * |δh * wh| + p.η) hu (by linarith [H.ma δh wh μha]) hZ hμ
    change _ ≤ z + p.u * (p.X + z) + p.u * (1 + p.u) * (p.D + eδ) * (1 + g) + p.η
    linarith
  -- M
  have hδδ : |δ * δ| ≤ p.D ^ 2 := by simpa [sq] using abs_mul_le hδ hδ
  set m1 := o.mul δh δh
  set e1 := eδ * (2 * p.D + eδ) + p.u * (p.D + eδ) ^ 2 + p.η
  have he1 : |m1 - δ * δ| ≤ e1 := by
    have a2 : |δh * δh - δ * δ| ≤ eδ * (2 * p.D + eδ) := by
      tri [abs_mul_le heδ (by tri [hδh, hδ] : |δh + δ| ≤ 2 * p.D + eδ)]
    linarith [round_step hu (H.mul δh δh) a2 hδδ]
  set ph := o.mul m1 ka
  set e2 := ka * e1 + p.u * ka * (p.D ^ 2 + e1) + p.η
  have hka0 : |ka| ≤ ka := (abs_of_nonneg (by linarith)).le
  have hP0 := abs_mul_le hδδ hka0
  have he2 : |ph - δ * δ * ka| ≤ e2 := by
    have a2 : |m1 * ka - δ * δ * ka| ≤ e1 * ka := by rw [← sub_mul]; exact abs_mul_le he1 hka0
    linarith [round_step hu (H.mul m1 ka) a2 hP0]
  set e3 := e2 * (1 + g) + p.D ^ 2 * ka * g
  have he3 : |ph * wh - δ * δ * ka * w| ≤ e3 := by tri [abs_mul_le he2 hwa1, abs_mul_le hP0 hwh]
  set Sh := o.add Mha Mhb
  set e4 := βa + βb + p.u * ((ka + kb) * p.D ^ 2 + βa + βb)
  have he4 : |Sh - (Ma + Mb)| ≤ e4 := by
    linarith [round_step (η := 0) (e := βa + βb) hu (by simpa using H.add Mha Mhb) (by tri [eMa, eMb])
      ((abs_of_nonneg (by linarith : 0 ≤ Ma + Mb)).trans_le hMab)]
  have hS : |ph * wh + Sh - (Ma + Mb + δ * δ * ka * w)| ≤ e3 + e4 := by tri [he3, he4]
  have hPa : |ph * wh| ≤ (ka + kb) * p.D ^ 2 + e3 := by
    have k2 := abs_mul_le hP0 ((abs_of_nonneg hw0).trans_le hw1)
    have k3 : 0 ≤ kb * p.D ^ 2 := by positivity
    tri [he3, k2]
  have t4 : p.u * (1 + p.u) * |ph * wh| ≤ p.u * (1 + p.u) * ((ka + kb) * p.D ^ 2 + e3) :=
    mul_le_mul_of_nonneg_left hPa (by positivity)
  have := round_step (η := p.u * (1 + p.u) * |ph * wh| + p.η) hu (by linarith [H.ma ph wh Sh]) hS hM
  change _ ≤ e3 + e4 + p.u * ((ka + kb) * p.D ^ 2 + e3 + e4) + p.u * (1 + p.u) * ((ka + kb) * p.D ^ 2 + e3) + p.η
  linarith

end ErrBounds

end
