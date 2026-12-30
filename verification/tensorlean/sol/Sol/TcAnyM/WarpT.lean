import Sol.TcAnyM.CtaT

/-! # The warp step of the CTA, for T tiles

The K = 512 `GemmWarpG` over the T-tile trace: a warp's collective step (ldmatrix, mma, the barrier,
shfl) keeps the CTA invariant `GInvT`, with each collective's data obligation as a hypothesis. -/

set_option linter.unusedSectionVars false
namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting ebind_ok eif_throw_ok)
open Sol.Tc.Gemm (body flat)

/-- The kind the place formula gives an instruction: its own when notable, `other` otherwise. -/
def kdW (i : Instr) : Kd := if notable (kdOf i) then kdOf i else .other

theorem kdT_eq_kdW {T k : Nat} {i : Instr} (h : ∀ kd, kdF T k = some kd ↔ notable (kdOf i) = true ∧ kd = kdOf i) :
    kdT T k = kdW i := by
  rcases kdT_instr h with ⟨hn, e⟩ | ⟨hn, e⟩ <;> rw [e] <;> simp [kdW, hn]

theorem gemmST_after {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) : ∀ k s, gemmST M T T0 m k = some s →
    tstep (iexT M T0 m) (decS T) s = none → ∀ k', k < k' → gemmST M T T0 m k' = none := by
  obtain ⟨e, he, -, hfr⟩ := runT_end' (M := M) hM hT0 hm hT h4
  exact codedS_after he hfr

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `bar.sync 0` for a warp: its lanes wait at barrier 0, and the warp joins the round. -/
theorem perform_bar0 {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {ths : List (Nat × Thread 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') (hI : q.2.instr = .bar true (.imm 0) none)
    (h : performCollective L ws sh = .ok (ths, sh')) :
    ths = ws.map (fun p => (p.1, { p.2.th with status := .atBar bid0 })) ∧
      sh' = { sh with bars := (upd sh.bars (L.rankOf q.1, bid0)
        ({ warps := (sh.bars (L.rankOf q.1, bid0)).warps ++ [q.1 / 32], count := none } : BarRound)) } := by
  subst hws
  unfold performCollective at h
  simp only [List.head?_cons] at h
  rw [hI] at h
  dsimp only at h
  obtain ⟨ops, hops, h⟩ := ebind_ok h
  -- the first lane's operands: barrier 0, no count
  rw [List.mapM_cons] at hops
  obtain ⟨o, ho, hops⟩ := ebind_ok hops
  obtain ⟨os, -, hops⟩ := ebind_ok hops
  simp only [hI, Thread.int?, Thread.eval] at ho
  simp [Option.mapM, pure, Except.pure, bind, Except.bind] at ho
  simp only [pure, Except.pure, Except.ok.injEq] at hops
  subst hops
  obtain ⟨_, h⟩ := eif_throw_ok h
  have hbid : q.2.barId? = some bid0 := by
    simp [Waiting.barId?, hI, Thread.int?, Thread.eval, bid0]
  rw [hbid] at h; dsimp only at h
  obtain ⟨_, h⟩ := eif_throw_ok h
  obtain ⟨_, h⟩ := eif_throw_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  subst ho
  exact ⟨by simp, by simp⟩

section W
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat}

/-- The kinds of place a warp collective other than the barrier stands at. -/
def WarpKd (k : Kd) : Prop := k = .other

theorem warpKd_facts (h9 : 9 ≤ T) {k : Nat} (hk : k < endT T) (h : WarpKd (kdT T k)) :
    cmT T (k + 1) = cmT T k ∧ phT T (k + 1) = phT T k ∧ lwT T (k + 1) = lwT T k ∧ ¬ IsCp T k ∧ kdT T k ≠ .bar := by
  obtain ⟨hcm, hph, hlw, -, -⟩ := step_atT h9 hk
  obtain ⟨hpb, -, hpa, -, -⟩ := places_atT h9 hk
  unfold WarpKd at h
  exact ⟨by rw [hcm, h]; rfl, by rw [hph, h]; rfl, by rw [hlw, h],
    (fun hm => by have := hpa.mpr hm; rw [h] at this; cases this), (by rw [h]; decide)⟩

/-- A warp step at a collective other than the barrier keeps the invariant: its lanes move one place
on, running, with their copy groups; shared memory, the barriers and the copies stay. -/
theorem ginv_warp (h9 : 9 ≤ T) {ths ths' : Fin 128 → SThread 𝕜} {loc loc' : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) (lane : Fin 128 → Bool)
    (hpos : ∀ i, lane i = true → TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (ks i + 1) (fun _ => True) (ths' i))
    (hsame : ∀ i, lane i = false → ths' i = ths i)
    (hl : ∀ i, lane i = true → ks i < endT T ∧ WarpKd (kdT T (ks i)) ∧ (ths i).th.status = .running ∧
      (ths' i).th.status = .running ∧ (ths' i).th.cpGroups = (ths i).th.cpGroups)
    (hsh : loc'.shared = loc.shared) (hinf : loc'.inflight = loc.inflight) (hbars : loc'.bars = loc.bars) :
    GInvT L envV M₀ W_all src dst M T T0 m ths' loc' (fun i => if lane i then ks i + 1 else ks i) δ p := by
  have hks : ∀ i, lane i = true → (if lane i then ks i + 1 else ks i) = ks i + 1 := fun i h => by simp [h]
  have hks' : ∀ i, lane i = false → (if lane i then ks i + 1 else ks i) = ks i := fun i h => by simp [h]
  -- the copy-group and place facts one place on
  have hop : ∀ o q, opOfT src dst T δ o q (if lane o then ks o + 1 else ks o) = opOfT src dst T δ o q (ks o) := by
    intro o q
    rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
    · rw [hks' o ho]
    · rw [hks o ho]
      obtain ⟨hk, hw, -⟩ := hl o ho
      simp only [opOfT, (warpKd_facts h9 hk hw).1]
  have hlat : ∀ o q, LatestT T q (if lane o then ks o + 1 else ks o) ↔ LatestT T q (ks o) := by
    intro o q
    rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
    · rw [hks' o ho]
    · rw [hks o ho, latest_succT]
      obtain ⟨hk, hw, -⟩ := hl o ho
      exact ⟨fun h => h.1, fun h => ⟨h, fun hm => absurd hm (warpKd_facts h9 hk hw).2.2.2.1⟩⟩
  have hcmo : ∀ o, cmT T (if lane o then ks o + 1 else ks o) = cmT T (ks o) := by
    intro o; rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
    · rw [hks' o ho]
    · rw [hks o ho]; obtain ⟨hk, hw, -⟩ := hl o ho; exact (warpKd_facts h9 hk hw).1
  have hlwo : ∀ o, lwT T (if lane o then ks o + 1 else ks o) = lwT T (ks o) := by
    intro o; rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
    · rw [hks' o ho]
    · rw [hks o ho]; obtain ⟨hk, hw, -⟩ := hl o ho; exact (warpKd_facts h9 hk hw).2.2.1
  -- a warp whose lanes all wait at the barrier has no lane of this step
  have hbar : ∀ w, (∀ i : Fin 128, i.val / 32 = w → (ths' i).th.status = .atBar bid0) ↔
      (∀ i : Fin 128, i.val / 32 = w → (ths i).th.status = .atBar bid0) := by
    intro w
    constructor
    · intro h i hi
      rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
      · rw [← hsame i hli]; exact h i hi
      · have := h i hi; rw [(hl i hli).2.2.2.1] at this; cases this
    · intro h i hi
      rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
      · rw [hsame i hli]; exact h i hi
      · have := h i hi; rw [(hl i hli).2.2.1] at this; cases this
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, hG.ple, fun i => ?_, ⟨?_, fun w => ?_⟩, fun key hk => ?_,
    fun op hop' => ?_, fun hpre o q hq hqk hlq hnot => ?_, ?_⟩
  rotate_right
  · rw [hsh]
    refine epi_frameT hG.epi (fun o q hq hqk => ?_)
    rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
    · rw [hks' o ho] at hqk; exact hqk
    · rw [hks o ho] at hqk
      by_contra hn
      have he : q = ks o := by omega
      obtain ⟨-, hw, -⟩ := hl o ho
      rw [← he, hq] at hw
      rcases hw with h | h | h <;> cases h
  · rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
    · rw [hks' i hli, hsame i hli]; exact hG.pos i
    · rw [hks i hli]; exact .inr (hpos i hli)
  · rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
    · rw [hks' i hli]; exact hG.le i
    · rw [hks i hli]; have := (hl i hli).1; omega
  · rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
    · rw [hks' i hli, hsame i hli]; exact hG.grp i
    · rw [hks i hli, (hl i hli).2.2.2.2, hG.grp i]
      obtain ⟨hk, hw, -⟩ := hl i hli
      rw [(warpKd_facts h9 hk hw).1]
  · rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
    · rw [hks' i hli, hsame i hli]; exact hG.stand i
    · rw [hks i hli]
      obtain ⟨hk, hw, hrun, hrun', -⟩ := hl i hli
      obtain ⟨-, hph, -, -, hnb⟩ := warpKd_facts h9 hk hw
      obtain ⟨hpb, -⟩ := places_atT h9 hk
      rcases hG.stand i with ⟨hp, hle, -⟩ | ⟨-, -, h⟩
      · refine .inl ⟨by rw [hph]; exact hp, fun h8 => ?_, .inl hrun'⟩
        have := hle h8
        have hne : ks i ≠ pos_bar T p := fun he => hnb (hpb.mpr ⟨p, h8, he.symm⟩)
        omega
      · rw [hrun] at h; cases h
  · rw [hbars]; exact hG.bars0.1
  · rw [hbars, hG.bars0.2 w, hbar w]
  · rw [hbars]; exact hG.barsO key hk
  · rw [hinf] at hop'
    obtain ⟨o, q, hq, hqk, rfl, hlq, hlwq⟩ := hG.infl op hop'
    refine ⟨o, q, hq, ?_, (hop o q).symm, (hlat o q).mpr hlq, ?_⟩
    · rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
      · rw [hks' o ho]; exact hqk
      · rw [hks o ho]; omega
    · rw [hcmo, hlwo]; exact hlwq
  · rw [hsh]
    have hpre' : ∀ i, ks i < epiT T := fun i => by
      have := hpre i
      rcases (Bool.eq_false_or_eq_true (lane i)).symm with hli | hli
      · rw [hks' i hli] at this; exact this
      · rw [hks i hli] at this; omega
    have hqk' : q < ks o := by
      by_cases hq' : q < ks o
      · exact hq'
      · exfalso
        rcases (Bool.eq_false_or_eq_true (lane o)).symm with ho | ho
        · rw [hks' o ho] at hqk; exact hq' hqk
        · rw [hks o ho] at hqk
          obtain ⟨hk, hw, -⟩ := hl o ho
          have : q = ks o := by omega
          exact (warpKd_facts h9 hk hw).2.2.2.1 (this ▸ hq)
    rw [hop, hinf] at hnot
    exact hG.cells hpre' o q hq hqk' ((hlat o q).mp hlq) hnot

theorem bar_pos (h9 : 9 ≤ T) {b : Nat} (hb : ∃ p, p < n_bar T ∧ pos_bar T p = b) :
    phT T b < n_bar T ∧ pos_bar T (phT T b) = b := by
  obtain ⟨p, hp, rfl⟩ := hb
  have : phT T (pos_bar T p) = p := cnt_bar h9 hp
  rw [this]; exact ⟨hp, rfl⟩

theorem bar_facts (h9 : 9 ≤ T) {k : Nat} (hk : k < endT T) (h : kdT T k = .bar) :
    cmT T (k + 1) = cmT T k ∧ lwT T (k + 1) = lwT T k ∧ ¬ IsCp T k := by
  obtain ⟨hcm, -, hlw, -, -⟩ := step_atT h9 hk
  obtain ⟨-, -, hpa, -, -⟩ := places_atT h9 hk
  exact ⟨by rw [hcm, h]; rfl, by rw [hlw, h], fun hm => by have := hpa.mpr hm; rw [h] at this; cases this⟩

/-- A warp's arrival at `bar.sync 0` keeps the invariant: its lanes move one place on and wait at
the barrier, and the warp joins the round. -/
theorem ginv_warp_bar (h9 : 9 ≤ T) {ths ths' : Fin 128 → SThread 𝕜} {loc loc' : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) (w : Nat) (hw4 : w < 4)
    (hpos : ∀ i : Fin 128, i.val / 32 = w →
      TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (ks i + 1) (fun _ => True) (ths' i))
    (hsame : ∀ i : Fin 128, i.val / 32 ≠ w → ths' i = ths i)
    (hl : ∀ i : Fin 128, i.val / 32 = w → ks i < endT T ∧ kdT T (ks i) = .bar ∧ (ths i).th.status = .running ∧
      (ths' i).th.status = .atBar bid0 ∧ (ths' i).th.cpGroups = (ths i).th.cpGroups)
    (hsh : loc'.shared = loc.shared) (hinf : loc'.inflight = loc.inflight)
    (hbars : loc'.bars = upd loc.bars (0, bid0)
      ({ warps := (loc.bars (0, bid0)).warps ++ [w], count := none } : BarRound)) :
    GInvT L envV M₀ W_all src dst M T T0 m ths' loc' (fun i => if i.val / 32 = w then ks i + 1 else ks i) δ p := by
  have hks : ∀ i : Fin 128, i.val / 32 = w → (if i.val / 32 = w then ks i + 1 else ks i) = ks i + 1 :=
    fun i h => by simp [h]
  have hks' : ∀ i : Fin 128, i.val / 32 ≠ w → (if i.val / 32 = w then ks i + 1 else ks i) = ks i :=
    fun i h => by simp [h]
  have hop : ∀ o q, opOfT src dst T δ o q (if o.val / 32 = w then ks o + 1 else ks o) = opOfT src dst T δ o q (ks o) := by
    intro o q
    by_cases ho : o.val / 32 = w
    · rw [hks o ho]; obtain ⟨hk, hb, -⟩ := hl o ho; simp only [opOfT, (bar_facts h9 hk hb).1]
    · rw [hks' o ho]
  have hlat : ∀ o q, LatestT T q (if o.val / 32 = w then ks o + 1 else ks o) ↔ LatestT T q (ks o) := by
    intro o q
    by_cases ho : o.val / 32 = w
    · rw [hks o ho, latest_succT]
      obtain ⟨hk, hb, -⟩ := hl o ho
      exact ⟨fun h => h.1, fun h => ⟨h, fun hm => absurd hm (bar_facts h9 hk hb).2.2⟩⟩
    · rw [hks' o ho]
  have hcmo : ∀ o : Fin 128, cmT T (if o.val / 32 = w then ks o + 1 else ks o) = cmT T (ks o) := by
    intro o
    by_cases ho : o.val / 32 = w
    · rw [hks o ho]; obtain ⟨hk, hb, -⟩ := hl o ho; exact (bar_facts h9 hk hb).1
    · rw [hks' o ho]
  have hlwo : ∀ o : Fin 128, lwT T (if o.val / 32 = w then ks o + 1 else ks o) = lwT T (ks o) := by
    intro o
    by_cases ho : o.val / 32 = w
    · rw [hks o ho]; obtain ⟨hk, hb, -⟩ := hl o ho; exact (bar_facts h9 hk hb).2.1
    · rw [hks' o ho]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, hG.ple, fun i => ?_, ⟨?_, fun w' => ?_⟩, fun key hk => ?_,
    fun op hop' => ?_, fun hpre o q hq hqk hlq hnot => ?_, ?_⟩
  rotate_right
  · rw [hsh]
    refine epi_frameT hG.epi (fun o q hq hqk => ?_)
    by_cases ho : o.val / 32 = w
    · rw [hks o ho] at hqk
      by_contra hn
      have he : q = ks o := by omega
      obtain ⟨-, hb, -⟩ := hl o ho
      rw [← he, hq] at hb; cases hb
    · rw [hks' o ho] at hqk; exact hqk
  · by_cases hi : i.val / 32 = w
    · rw [hks i hi]; exact .inr (hpos i hi)
    · rw [hks' i hi, hsame i hi]; exact hG.pos i
  · by_cases hi : i.val / 32 = w
    · rw [hks i hi]; have := (hl i hi).1; omega
    · rw [hks' i hi]; exact hG.le i
  · by_cases hi : i.val / 32 = w
    · rw [hks i hi, (hl i hi).2.2.2.2, hG.grp i]
      obtain ⟨hk, hb, -⟩ := hl i hi
      rw [(bar_facts h9 hk hb).1]
    · rw [hks' i hi, hsame i hi]; exact hG.grp i
  · by_cases hi : i.val / 32 = w
    · rw [hks i hi]
      obtain ⟨hk, hb, hrun, hst', -⟩ := hl i hi
      obtain ⟨hpb, -⟩ := places_atT h9 hk
      rcases hG.stand i with ⟨hp, -, -⟩ | ⟨-, -, h⟩
      · obtain ⟨h8, hbp⟩ := bar_pos h9 (hpb.mp hb)
        rw [hp] at h8 hbp
        exact .inr ⟨h8, by rw [hbp], hst'⟩
      · rw [hrun] at h; cases h
    · rw [hks' i hi, hsame i hi]; exact hG.stand i
  · rw [hbars]; simp [upd]
  · rw [hbars]
    simp only [upd, if_true, List.mem_append, List.mem_singleton]
    by_cases hw' : w' = w
    · subst hw'
      simp only [or_true, true_iff]
      refine ⟨hw4, fun i hi => (hl i hi).2.2.2.1⟩
    · simp only [hw', or_false]
      rw [hG.bars0.2 w']
      have : ∀ i : Fin 128, i.val / 32 = w' → ths' i = ths i := fun i hi => hsame i (by omega)
      constructor
      · rintro ⟨h4, h⟩; exact ⟨h4, fun i hi => by rw [this i hi]; exact h i hi⟩
      · rintro ⟨h4, h⟩; exact ⟨h4, fun i hi => by rw [← this i hi]; exact h i hi⟩
  · rw [hbars]; simp only [upd, hk, if_false]; exact hG.barsO key hk
  · rw [hinf] at hop'
    obtain ⟨o, q, hq, hqk, rfl, hlq, hlwq⟩ := hG.infl op hop'
    refine ⟨o, q, hq, ?_, (hop o q).symm, (hlat o q).mpr hlq, ?_⟩
    · by_cases ho : o.val / 32 = w
      · rw [hks o ho]; omega
      · rw [hks' o ho]; exact hqk
    · rw [hcmo, hlwo]; exact hlwq
  · rw [hsh]
    have hpre' : ∀ i, ks i < epiT T := fun i => by
      have := hpre i
      by_cases hi : i.val / 32 = w
      · rw [hks i hi] at this; omega
      · rw [hks' i hi] at this; exact this
    have hqk' : q < ks o := by
      by_cases hq' : q < ks o
      · exact hq'
      · exfalso
        by_cases ho : o.val / 32 = w
        · rw [hks o ho] at hqk
          obtain ⟨hk, hb, -⟩ := hl o ho
          have : q = ks o := by omega
          exact (bar_facts h9 hk hb).2.2 (this ▸ hq)
        · rw [hks' o ho] at hqk; exact hq' hqk
    rw [hop, hinf] at hnot
    exact hG.cells hpre' o q hq hqk' ((hlat o q).mp hlq) hnot

end W

/-- The GEMM's barriers are all `bar.sync 0`. -/
def barOK (gi : GInstr) : Bool :=
  match gi.instr with
  | .bar true (.imm 0) none => true
  | .bar .. => false
  | _ => true

def barsOK : Bool := (flat body).all barOK

theorem barsOK_ok : barsOK = true := by decide +kernel

theorem bar_form {gi : GInstr} (h1 : barOK gi = true) {sy : Bool} {a : Operand B32} {b : Option (Operand B32)}
    (h2 : gi.instr = .bar sy a b) : sy = true ∧ a = .imm 0 ∧ b = none := by
  unfold barOK at h1
  rw [h2] at h1
  split at h1 <;> simp_all

/-! ## The warp step on the trace simulation -/

section T
open PtxSem.Symbolic.Reconstruct.FootprintCert (group_mem_waiting group_mem_sameWarp)

variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)
  (hinit : ∀ (i : Fin 128) (rf : RegFile 𝕜),
    (gemmST M T T0 m 0).isSome ∧ (∀ s, gemmST M T T0 m 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest → iexT M T0 m s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decS T g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin 128) k sw, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin 128), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k)

local notation "TS" => trSim hinit gemmST_next (gemmST_end hM hT0 hm hT h4) (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc

/-- A member of a warp group is at its place's thread invariant, at an instruction. -/
theorem member_tinv {ks δ : Fin 128 → Nat} {p : Nat} {s : SCTAConfig 𝕜 128} {t₀ : Nat}
    {ws : List (Nat × Waiting 𝕜)} (hG : GInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal ks δ p)
    (hgrp : group s.laneState t₀ = .ok (some ws)) (i : Fin 128) (hi : (ws.lookup i.val).isSome = true) :
    TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (ks i) (fun _ => True) (s.threads i) ∧
      ∃ g k, (s.threads i).cont = .instr g :: k ∧ (s.threads i).th.status = .running ∧
        g.instr.collective?.isSome = true ∧ ws.lookup i.val = some ⟨(s.threads i).th, g.instr, g.site⟩ := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi
  have hls := group_mem_waiting hgrp _ (lookup_some_mem hw)
  simp only at hls
  obtain ⟨ht, g, k, hc, hrun, hcl, hwe⟩ := laneState_waiting hls
  have hfin : (⟨i.val, ht⟩ : Fin 128) = i := Fin.ext rfl
  rw [hfin] at hc hrun hwe
  refine ⟨?_, g, k, hc, hrun, hcl, by rw [hw, hwe]⟩
  rcases hG.pos i with ⟨-, h0⟩ | hT
  · rw [hc] at h0
    have hb : body = .instr g := (List.cons.inj h0).1.symm
    have := body_tagT
    rw [hb] at this
    cases this
  · exact hT

include hM hT0 hm hT h4 hinit hinstr hdec hW hWc in
/-- A warp step keeps the GEMM's CTA invariant, where each collective's data obligation holds. -/
theorem warp_cta (hcl : L.clustered = false)
    (hldm : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (ds : List (Reg B32)) (a : Address B32),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .ldmatrix false ds a →
      ∀ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32))) →
        (∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j)) →
        (∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) →
        (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hmma : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (d a b c : List (Reg B32)),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .mmaSync .m16n8k16 .bf16 d a b c false →
      ∃ (xa xb xc : Nat → Nat → 𝕜),
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xa (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xb (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (c[i]?).bind
          (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map fun k =>
            (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hshfl : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (d : Reg B32) (a : Operand B32) (z : Int),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) →
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.instr.collective?.isSome = true → g = g0) ∧
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ []) ∧
      ∀ (hb : t₀ / 32 * 32 < 128) (i : Fin 128), i.val / 32 = t₀ / 32 → ∀ u, envV i (.warpValue g0.site 0 0) = some u →
        Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, hb⟩).th.eval a) ∧ u.IntFits .w32)
    (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State) (t₀ : Nat) (ws : List (Nat × Waiting 𝕜))
    (ths : List (Nat × Thread 𝕜)) (sh' : CTAShared 𝕜)
    (hinv : ∀ i, (TS i).inv (σ i) (s.threads i)) (hP : PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws)) (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    (hshd : sh'.shared = s.sh.shared) (hinf : sh'.inflight = s.sh.inflight) :
    PInvT L envV M₀ W_all src dst M T T0 m (fun i => match ths.lookup i.val with
      | some th => { th := th, cont := (s.threads i).cont.tail }
      | none => s.threads i) sh'.toCTALocal := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨ks, δ, p, hG⟩ := id hP
  have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
    cases hl : s.laneState t₀ with
    | waiting w => exact ⟨w, rfl⟩
    | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
  obtain ⟨w₀, hl0⟩ := hw0
  obtain ⟨ht0, g0, k0, hc0, hrun0, hcol0, hw₀⟩ := laneState_waiting hl0
  have hn' : t₀ / 32 * 32 + 32 ≤ 128 := by omega
  have hok := cta_collT hM hT0 hm hT h4 hP ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
  have huq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0 :=
    fun t _ g k hc hs => cta_uniqT hM hT0 hm hT h4 hP t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 hs
  -- the members' simulation states at their places
  let σP : ∀ i : Fin 128, (TS i).State := fun i =>
    if (ws.lookup i.val).isSome then (ks i, fun _ => True) else σ i
  have hσP : ∀ i : Fin 128, (ws.lookup i.val).isSome = true → σP i = (ks i, fun _ => True) :=
    fun i hi => by dsimp only [σP]; exact if_pos hi
  have hinvP : ∀ i, (TS i).inv (σP i) (s.threads i) := by
    intro i
    by_cases hi : (ws.lookup i.val).isSome = true
    · rw [hσP i hi]; exact (member_tinv hG hgrp i hi).1
    · have : σP i = σ i := by simp only [σP, hi]; rfl
      rw [this]; exact hinv i
  -- a member's place is before the end and stands for its instruction
  have hhead : ∀ i : Fin 128, (ws.lookup i.val).isSome = true → ∀ g k, (s.threads i).cont = .instr g :: k →
      ks i < endT T ∧ kdT T (ks i) = kdW g.instr := by
    intro i hi g k hc
    obtain ⟨s0, hs0, hcs, -⟩ := (member_tinv hG hgrp i hi).1
    rw [hc] at hcs
    obtain ⟨hk, -, hkd⟩ := head_info_T hM hT0 hm hT h4 hs0 hcs.symm
    exact ⟨hk, kdT_eq_kdW hkd⟩
  -- the new threads
  set ths' : Fin 128 → SThread 𝕜 := fun i => match ths.lookup i.val with
    | some th => { th := th, cont := (s.threads i).cont.tail }
    | none => s.threads i with hths'
  rcases hok with hok | ⟨d, a, z, hg, hz⟩
  · rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
    · -- ldmatrix
      obtain ⟨q, pp, V, hq, hp, hal, hmb, hv⟩ := ldm_lane_facts hn' hgrp hexec ht0 hc0 hg hlen huq
      have henv := hldm s σP t₀ ws ht0 g0 k0 ds a hinvP hP hgrp hc0 hg q pp V hq hp hv
      obtain ⟨hsh, σ', hinv', -, hpos', hlane', hnon'⟩ := warp_sound_ldm_tr hinit gemmST_next (gemmST_end hM hT0 hm hT h4)
        (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc hinvP hn' hgrp hexec ht0 hc0 hg hlen huq q pp V hq hp hal hmb hv henv
      have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
      obtain ⟨W, hws, -, hWt⟩ := warp_lanes hn' hgrp ht0 hc0 hkind huq
      have hlw : ∀ i : Fin 128, i.val / 32 = t₀ / 32 → (ws.lookup i.val).isSome = true := by
        intro i hi
        rw [hws, lookup_range_map, if_pos (by omega)]; rfl
      subst hsh
      refine ⟨_, δ, p, ginv_warp h9 hG (fun i => decide (i.val / 32 = t₀ / 32)) (fun i hi => ?_) (fun i hi => ?_)
        (fun i hi => ?_) rfl rfl rfl⟩
      · have hi' : i.val / 32 = t₀ / 32 := of_decide_eq_true hi
        have h2 : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (σ' i).1 (σ' i).2 (ths' i) := hinv' i
        rw [hpos' i, hσP i (hlw i hi'), if_pos hi'] at h2
        exact tinv_mono h2 (fun _ _ => trivial)
      · have hi' : ¬ i.val / 32 = t₀ / 32 := by simpa using hi
        simp only [hths', hnon' i hi']
      · have hi' : i.val / 32 = t₀ / 32 := of_decide_eq_true hi
        obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt i hi'
        obtain ⟨hk, hkd⟩ := hhead i (hlw i hi') g0 kt hct
        obtain ⟨th, hth, hcg, hst⟩ := hlane' i hi'
        refine ⟨hk, by rw [hkd, hg]; rfl, hrun, ?_, ?_⟩
        · simp only [hths', hth]; rw [hst, hrun]
        · simp only [hths', hth]; exact hcg
    · -- mma
      obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σP t₀ ws ht0 g0 k0 d a b c hinvP hP hgrp hc0 hg
      obtain ⟨hsh, σ', hinv', -, hpos', hlane', hnon'⟩ := warp_sound_mma_tr hinit gemmST_next (gemmST_end hM hT0 hm hT h4)
        (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc hinvP hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc hA hB hC henv
      have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
      obtain ⟨W, hws, -, hWt⟩ := warp_lanes hn' hgrp ht0 hc0 hkind huq
      have hlw : ∀ i : Fin 128, i.val / 32 = t₀ / 32 → (ws.lookup i.val).isSome = true := by
        intro i hi
        rw [hws, lookup_range_map, if_pos (by omega)]; rfl
      subst hsh
      refine ⟨_, δ, p, ginv_warp h9 hG (fun i => decide (i.val / 32 = t₀ / 32)) (fun i hi => ?_) (fun i hi => ?_)
        (fun i hi => ?_) rfl rfl rfl⟩
      · have hi' : i.val / 32 = t₀ / 32 := of_decide_eq_true hi
        have h2 : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (σ' i).1 (σ' i).2 (ths' i) := hinv' i
        rw [hpos' i, hσP i (hlw i hi'), if_pos hi'] at h2
        exact tinv_mono h2 (fun _ _ => trivial)
      · have hi' : ¬ i.val / 32 = t₀ / 32 := by simpa using hi
        simp only [hths', hnon' i hi']
      · have hi' : i.val / 32 = t₀ / 32 := of_decide_eq_true hi
        obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt i hi'
        obtain ⟨hk, hkd⟩ := hhead i (hlw i hi') g0 kt hct
        obtain ⟨th, hth, hcg, hst⟩ := hlane' i hi'
        refine ⟨hk, by rw [hkd, hg]; rfl, hrun, ?_, ?_⟩
        · simp only [hths', hth]; rw [hst, hrun]
        · simp only [hths', hth]; exact hcg
    · -- bar.sync 0
      have hmem0 := (atPos_headT hM hT0 hm hT h4 (hG.pos ⟨t₀, ht0⟩) hc0).1
      obtain ⟨-, rfl, rfl⟩ := bar_form (List.all_eq_true.mp barsOK_ok g0 hmem0) hg
      have hw₀bar : w₀.instr = .bar true (.imm 0) none := by rw [hw₀]; exact hg
      have hcolA : w₀.instr.collective? = some true := by rw [hw₀bar]; rfl
      have hmemA := group_aligned_mem hgrp hl0 hcolA
      have hsame := group_mem_sameWarp hgrp
      -- every member waits at `g0`
      have hmemg : ∀ i : Fin 128, (ws.lookup i.val).isSome = true → ∃ k, (s.threads i).cont = .instr g0 :: k ∧
          ws.lookup i.val = some ⟨(s.threads i).th, g0.instr, g0.site⟩ := by
        intro i hi
        obtain ⟨-, g, k, hc, -, -, hlk⟩ := member_tinv hG hgrp i hi
        have hpm := lookup_some_mem hlk
        have hsite : g.site = g0.site := by
          have := (hmemA _ hpm).2
          rw [hw₀] at this
          exact this
        have hiw : i.val / 32 = t₀ / 32 := hsame _ hpm
        have := huq i hiw g k hc hsite
        subst this
        exact ⟨k, hc, hlk⟩
      have hin : ∀ i : Fin 128, (ws.lookup i.val).isSome = true → i.val / 32 = t₀ / 32 := by
        intro i hi
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi
        exact hsame _ (lookup_some_mem hw)
      -- the lane that formed the group is a member, at a barrier: the phase is before the end
      have ht0m : (ws.lookup t₀).isSome = true := by
        obtain ⟨w, hw⟩ := PtxSem.Symbolic.Reconstruct.WarpBfly.group_bar_full hgrp hl0 hw₀bar
          (t₀ % 32) (Nat.mod_lt _ (by omega))
          (by rw [show t₀ / 32 * 32 + t₀ % 32 = t₀ by omega, hl0]; simp)
          (by rw [show t₀ / 32 * 32 + t₀ % 32 = t₀ by omega, hl0]; simp)
        have := lookup_isSome_of_mem hw
        rwa [show t₀ / 32 * 32 + t₀ % 32 = t₀ by omega] at this
      have hp8 : p < n_bar T := by
        obtain ⟨hk, hkd⟩ := hhead ⟨t₀, ht0⟩ ht0m g0 k0 hc0
        rw [hg] at hkd
        replace hkd : kdT T (ks ⟨t₀, ht0⟩) = .bar := by rw [hkd]; rfl
        obtain ⟨hpb, -⟩ := places_atT h9 hk
        rcases hG.stand ⟨t₀, ht0⟩ with ⟨hph, -, -⟩ | ⟨-, -, h⟩
        · have := (bar_pos h9 (hpb.mp hkd)).1; rw [hph] at this; exact this
        · rw [hrun0] at h; cases h
      -- every lane of the warp is a member
      have hall : ∀ i : Fin 128, i.val / 32 = t₀ / 32 → (ws.lookup i.val).isSome = true := by
        intro i hi
        have hst := hG.stand i
        have hnex : (s.threads i).th.status ≠ .exited := by
          intro he
          rcases hst with ⟨hph, -, h | ⟨hend, _⟩⟩ | ⟨-, -, h⟩
          · rw [he] at h; cases h
          · rw [hend, ph_endT h9] at hph; omega
          · rw [he] at h; cases h
        have hlt : ks i < endT T := by
          rcases hst with ⟨-, hle, -⟩ | ⟨-, he, -⟩
          · have := hle hp8; have := bar_leT h9 hp8; omega
          · rw [he]; exact bar_succ_ltT h9 hp8
        have hne : (s.threads i).cont ≠ [] := by
          rcases hG.pos i with ⟨-, h0⟩ | ⟨s0, hs0, hc0', -⟩
          · rw [h0]; simp
          · rw [hc0']; exact gemmST_ne_nil hM hT0 hm hT h4 hs0 hlt
        have hl : s.laneState i.val ≠ .exited := by
          unfold SCTAConfig.laneState
          rw [dif_pos i.isLt]
          simp only
          rw [if_neg (by
            rintro (h | h)
            · exact hnex h
            · exact hne (List.isEmpty_iff.mp h))]
          split <;> (try split) <;> simp
        have hla : s.laneState i.val ≠ .absent := by
          unfold SCTAConfig.laneState
          rw [dif_pos i.isLt]
          simp only
          split <;> (try split) <;> (try split) <;> simp
        obtain ⟨w, hw⟩ := PtxSem.Symbolic.Reconstruct.WarpBfly.group_bar_full hgrp hl0 hw₀bar
          (i.val % 32) (Nat.mod_lt _ (by omega))
          (by rw [show t₀ / 32 * 32 + i.val % 32 = i.val by omega]; exact hla)
          (by rw [show t₀ / 32 * 32 + i.val % 32 = i.val by omega]; exact hl)
        have := lookup_isSome_of_mem hw
        rwa [show t₀ / 32 * 32 + i.val % 32 = i.val by omega] at this
      -- the warp's step
      obtain ⟨hglob, -, -, σ', hinv', -, hpos'⟩ := warp_sound_bar_tr hinit gemmST_next (gemmST_end hM hT0 hm hT h4)
        (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc hinvP hgrp hexec ht0 hc0 hg huq
      obtain ⟨q, ws', hwsq⟩ : ∃ q ws', ws = q :: ws' := by
        cases ws with
        | nil => simp at ht0m
        | cons q ws' => exact ⟨q, ws', rfl⟩
      have hqI : q.2.instr = .bar true (.imm 0) none := by
        have hq1 : (ws.lookup q.1).isSome = true := by rw [hwsq]; simp [List.lookup]
        obtain ⟨hqw, -⟩ := laneState_waiting (group_mem_waiting hgrp q (by rw [hwsq]; exact List.mem_cons_self))
        obtain ⟨-, -, hlk⟩ := hmemg ⟨q.1, hqw⟩ hq1
        rw [hwsq] at hlk
        simp only [List.lookup, beq_self_eq_true] at hlk
        rw [Option.some.inj hlk]
        exact hg
      obtain ⟨res, hperf, hths⟩ := execWarp_perform_gen hwsq hqI hexec
      obtain ⟨hres, hsh'⟩ := perform_bar0 hwsq hqI hperf
      have hq1w : q.1 / 32 = t₀ / 32 := hsame q (by rw [hwsq]; exact List.mem_cons_self)
      have hlkT : ∀ i : Fin 128, ths.lookup i.val = (ws.lookup i.val).map (fun w =>
          ({ { w.th with status := .atBar bid0 } with
            wg := ({ w.th with status := .atBar bid0 } : Thread 𝕜).wg.note
              (((ws.lookup i.val).map (·.instr)).getD .ret) } : Thread 𝕜)) := by
        intro i
        rw [hths, Sol.Tc.SymTc.lookup_map_snd, hres, Sol.Tc.SymTc.lookup_map_snd, Option.map_map]
        rfl
      have hnoneT : ∀ i : Fin 128, ws.lookup i.val = none → ths.lookup i.val = none := by
        intro i h; rw [hlkT i, h]; rfl
      have hsomeT : ∀ (i : Fin 128) w, ws.lookup i.val = some w → ∃ th, ths.lookup i.val = some th ∧
          th.status = .atBar bid0 ∧ th.cpGroups = w.th.cpGroups := by
        intro i w h
        rw [hlkT i, h]
        exact ⟨_, rfl, rfl, rfl⟩
      refine ⟨_, δ, p, ginv_warp_bar h9 hG (t₀ / 32) (by omega) (fun i hi => ?_) (fun i hi => ?_)
        (fun i hi => ?_) ?_ ?_ ?_⟩
      · have hm := hall i hi
        have h2 : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (σ' i).1 (σ' i).2 (ths' i) := hinv' i
        rw [hpos' i, hσP i hm, if_pos hm] at h2
        exact tinv_mono h2 (fun _ _ => trivial)
      · have hn : ws.lookup i.val = none := by
          cases h : ws.lookup i.val with
          | none => rfl
          | some w => exact absurd (hin i (by simp [h])) hi
        simp only [hths', hnoneT i hn]
      · have hm := hall i hi
        obtain ⟨k, hc, hlk⟩ := hmemg i hm
        obtain ⟨hk, hkd⟩ := hhead i hm g0 k hc
        obtain ⟨-, -, -, -, hrun, -, -⟩ := member_tinv hG hgrp i hm
        obtain ⟨th, hth, hst, hcg⟩ := hsomeT i _ hlk
        refine ⟨hk, by rw [hkd, hg]; rfl, hrun, ?_, ?_⟩
        · simp only [hths', hth]; exact hst
        · simp only [hths', hth]; exact hcg
      · show sh'.shared = s.sh.shared
        rw [hsh']
      · show sh'.inflight = s.sh.inflight
        rw [hsh']
      · show sh'.bars = _
        rw [hsh']
        simp only [Launch.rankOf, hcl, Bool.false_eq_true, if_false, hq1w]

  · -- shfl
    obtain ⟨hcol, hnoex, henv⟩ := hshfl s σP t₀ ws ht0 g0 k0 d a z hinvP hP hgrp hc0 hg
    obtain ⟨hsh, σ', hinv', -, hpos', hlane', hiff, hnon'⟩ := warp_sound_shfl_tr hinit gemmST_next (gemmST_end hM hT0 hm hT h4)
      (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc hinvP hn' hgrp hexec ht0 hc0 hg hz hcol hnoex (henv (by omega))
    subst hsh
    refine ⟨_, δ, p, ginv_warp h9 hG (fun i => (ws.lookup i.val).isSome) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_) rfl rfl rfl⟩
    · have h2 : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (σ' i).1 (σ' i).2 (ths' i) := hinv' i
      rw [hpos' i, hσP i hi, if_pos hi] at h2
      exact tinv_mono h2 (fun _ _ => trivial)
    · have hn : ws.lookup i.val = none := by simpa using hi
      simp only [hths', hnon' i hn]
    · obtain ⟨-, g, k, hc, hrun, hcl, -⟩ := member_tinv hG hgrp i hi
      have hg0 := hcol i ((hiff i).mp hi) g k hc hcl
      subst hg0
      obtain ⟨hk, hkd⟩ := hhead i hi _ k hc
      refine ⟨hk, by rw [hkd, hg]; rfl, hrun, ?_, ?_⟩
      · cases hl : ths.lookup i.val with
        | none => simp only [hths', hl]; exact hrun
        | some th => simp only [hths', hl]; rw [(hlane' i th hl).2, hrun]
      · cases hl : ths.lookup i.val with
        | none => simp only [hths', hl]
        | some th => simp only [hths', hl]; exact (hlane' i th hl).1

end T

end Sol.TcAnyM.ThreadM
