import Sol.TcK512.GemmGridP0E
import Sol.TcK512.GemmGridP1E
import Sol.TcK512.GemmGridP2E
import Sol.TcK512.GemmGridP3E
import Sol.TcK512.GemmGridWE
import Sol.TcK512.GemmGridG

/-! # The edge launch's grid theorem

Global writes happen only at the output stores whose branch the thread takes; each is 32-bit,
unguarded and, by its branch's test (`row < M`, `col < N`), in the C tensor
`[pC, pC + 2 M N Z)`; every copy that reads, reads A `[pA, pA + 1024 M Z)` or B
`[pB, pB + 1024 N Z)`, by its row test. With the CTA obligation `gemmCtaFull` this gives
`sgrid_finished_finalMem_sound_of_noClc` for the launch (`gemm_grid`). -/

namespace Sol.TcK512.GemmGridE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK512.GemmRunE
open Sol.Tc.Gemm (body flat)
open Sol.TcK512.GemmPosE Sol.TcK512.GemmAddrE
open Sol.TcK512.GemmInvG (cpaPos)
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

theorem thOK_at {t : Nat} (ht : t < 128) : ((List.range 4).all fun b => wrCert t b) = true ∧ srcCert t = true := by
  have h : thOK (t / 32) = true := by
    have : t / 32 < 4 := by omega
    interval_cases h : t / 32
    exacts [thOK_0, thOK_1, thOK_2, thOK_3]
  have := List.all_eq_true.mp h t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa only [Bool.and_eq_true] using this

/-- A step's writes come from a place with an instruction at its head. -/
theorem writes_mem {m k : Nat} {sw : SymGlobalWrite} (h : sw ∈ writesAt iex (decV m) (gemmSV m) k) :
    ∃ s gi rest r, gemmSV m k = some s ∧ s.cont = .instr gi :: rest ∧ iex s.regs gi = some r ∧ sw ∈ r.writes := by
  unfold writesAt at h
  rcases hs : gemmSV m k with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases ht : tstep iex (decV m) s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only at h
  unfold tstep at ht
  split_ifs at ht
  split at ht
  case h_6 gi rest hc =>
    split at ht
    · cases ht
    unfold tinstr at ht
    rcases hie : iex s.regs gi with _ | r'
    · rw [hie] at ht; cases ht
    rw [hie] at ht
    simp only at ht
    split_ifs at ht <;>
      (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht
       exact ⟨s, gi, rest, r', rfl, hc, hie, h⟩)
  all_goals (repeat' split at ht)
  all_goals first
    | (cases ht; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht; simp [SymTc.nilRes] at h)

theorem wrWalk_at {m : Nat} : ∀ (n : Nat) (c : CSt), wrWalk m n c = true →
    ∀ j ≤ n, ∀ c' s, cstepN body iex (decV m) j c = some c' → cdecode body c' = some s →
      (wrOf s).all (wrIn m) = true
  | 0, c, h, j, hj, c', s, hc, hs => by
    have : j = 0 := by omega
    subst this
    simp only [cstepN, Option.some.injEq] at hc; subst hc
    simp only [wrWalk, hs, Option.map_some, Option.getD_some] at h; exact h
  | n + 1, c, h, j, hj, c', s, hc, hs => by
    simp only [wrWalk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simp only [cstepN, Option.some.injEq] at hc; subst hc
      have := h.1; simp only [hs, Option.map_some, Option.getD_some] at this; exact this
    · simp only [cstepN] at hc
      rcases ht : ctstep body iex (decV m) c with _ | ⟨c1, r1⟩
      · rw [ht] at hc; cases hc
      rw [ht] at hc h
      exact wrWalk_at n c1 h.2 j (by omega) c' s hc hs

/-- Every write of choice `m`'s trace is a write of a block whose branch the choice takes. -/
theorem write_in {m : Nat} (hm : m < 16) {k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt iex (decV m) (gemmSV m) k) :
    ∃ b, b < 4 ∧ (bv m).getD b true = false ∧ sw ∈ wb.getD b [] := by
  obtain ⟨s, gi, rest, r, hs, hc, hie, hsw⟩ := writes_mem h
  obtain ⟨hk, htab, hmem, -⟩ := head_info hm hs hc
  rcases iex_w hie hmem with hw | ⟨t, w, a, vs, hgi⟩
  · rw [hw] at hsw; cases hsw
  have hkE : kE ≤ k := by
    by_contra hkE
    have hok := Sol.TcK512.GemmFootG.stvPlOK_ok
    simp only [Sol.TcK512.GemmFootG.stvPlOK, Bool.and_eq_true, List.all_eq_true] at hok
    have hsite := hok.1 gi hmem
    rw [hgi] at hsite
    have hpl := hok.2 k (List.mem_range.mpr (by simp only [kE] at hkE; omega))
    rw [← Sol.TcK512.GemmBridgeE.tabAt_eq' m (by omega), htab] at hpl
    simp only at hpl
    simp at hsite hpl
    simp only [kE] at hkE
    omega
  have hall : (wrOf s).all (wrIn m) = true := by
    rw [show k = kE + (k - kE) by omega, Sol.TcK512.GemmFootE.gemmSV_tail] at hs
    rcases hcs : cstepN body iex (decV m) (k - kE) cEndLE with _ | c
    · rw [hcs] at hs; cases hs
    rw [hcs, Option.bind_some] at hs
    have hw := List.all_eq_true.mp wrWalkOK_ok m (List.mem_range.mpr hm)
    exact wrWalk_at _ _ hw (k - kE) (by simp only [endV] at hk; omega) c s hcs hs
  have hin : wrIn m sw = true := by
    apply List.all_eq_true.mp hall
    simp only [wrOf, hc, hie, Option.map_some, Option.getD_some]; exact hsw
  simp only [wrIn, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hin
  obtain ⟨b, hb, hbv, w, hw, he⟩ := hin
  exact ⟨b, hb, hbv, by rw [wEq_eq he]; exact hw⟩

/-- What the checks say of one output write. -/
theorem out_facts {m : Nat} (hm : m < 16) {k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt iex (decV m) (gemmSV m) k) :
    ∃ b, b < 4 ∧ (bv m).getD b true = false ∧ sw.width = .w32 ∧ sw.guard = .const 1 ∧
      ∀ t < 128, ∃ p X1 Y1 X2 Y2, pev (CT t) sw.addr = some p ∧
        gCmp t (gsE.getD b .unknown) = some ((X1, Y1), (X2, Y2)) ∧ certC p X1 Y1 X2 Y2 = true := by
  obtain ⟨b, hb, hbv, hsw⟩ := write_in hm h
  have hc : ∀ t < 128, wrCert t b = true := fun t ht =>
    List.all_eq_true.mp (thOK_at ht).1 b (List.mem_range.mpr hb)
  have h0 := List.all_eq_true.mp (hc 0 (by omega)) sw hsw
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hw, hg⟩, -⟩ := h0
  refine ⟨b, hb, hbv, hw, ?_, fun t ht => ?_⟩
  · split at hg
    · assumption
    · cases hg
  · have h1 := List.all_eq_true.mp (hc t ht) sw hsw
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    split at h2
    · rename_i p X1 Y1 X2 Y2 hp hg'
      exact ⟨p, X1, Y1, X2, Y2, hp, hg', h2⟩
    · cases h2

/-! ## The grid -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {M N pA pB pC : Nat}

open Sol.TcK512.GemmEnvE Sol.TcK512.GemmInstrE Sol.TcK512.GemmLaunchE PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

theorem w_all_facts {c : Fin Lg.nctaid.size} {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all (mvL Lg c) i) :
    ∃ b, b < 4 ∧ (bv (mvL Lg c i)).getD b true = false ∧ sw.width = .w32 ∧ sw.guard = .const 1 ∧
      ∀ t < 128, ∃ p X1 Y1 X2 Y2, pev (CT t) sw.addr = some p ∧
        gCmp t (gsE.getD b .unknown) = some ((X1, Y1), (X2, Y2)) ∧ certC p X1 Y1 X2 Y2 = true := by
  obtain ⟨k, hk⟩ := hWc_ok (mvL Lg c) i sw h
  exact out_facts (Sol.TcK512.GemmRunE.mvOf_lt _ _) hk

/-- A thread's choice's bit `b`: whether it skips the `b`-th store. -/
theorem bv_mvOf (a : Nat → Int) (t : Nat) {b : Nat} (hb : b < 4) :
    (bv (mvOf a t)).getD b true = gB a t (gsE.getD b .unknown) := by
  have hl := gs_len
  simp only [mvOf, bv]
  rcases h : gsE with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, r⟩⟩⟩⟩⟩ <;> rw [h] at hl <;> simp at hl
  interval_cases b <;>
  · simp only [List.range, List.range.loop, List.foldr, List.getD_cons_zero, List.getD_cons_succ, List.map]
    generalize gB a t g0 = b0
    generalize gB a t g1 = b1
    generalize gB a t g2 = b2
    generalize gB a t g3 = b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

section
variable (hF : LaunchE Lg M N pA pB pC)
include hF

theorem eval_mP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) mP = M := by
  have h8 := intAt_of hF (off := 8) (w := .w32) (z := M) rfl
  simp only [mP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const,
    aOf, h8, Option.getD_some]; ring

theorem eval_nP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) nP = N := by
  have h40 := intAt_of hF (off := 40) (w := .w32) (z := N) rfl
  have hNl := hF.Nlo; have hN8 := hF.N8
  simp only [nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const,
    aOf, h40, Option.getD_some]; omega

theorem eval_a4 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 4) = pA := by
  have h := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have := hF.pA16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a5 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 5) = pB := by
  have h := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have := hF.pB16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a6 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 6) = pC := by
  have h := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have := hF.pC16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a7 (c : Fin Lg.nctaid.size) : 0 ≤ eval (aOf Lg c) (atom 7) ∧ eval (aOf Lg c) (atom 7) + 1 ≤ Lg.nctaid.z := by
  have := (dim3_pos_lt c.isLt).2.2
  simp only [Sol.Tc.Poly.eval_atom, aOf]; omega

/-- An output write's address, at the CTA's symbol values, for a thread whose branch test fails. -/
theorem certC_eval (c : Fin Lg.nctaid.size) {p X1 Y1 X2 Y2 : Poly} (hc : certC p X1 Y1 X2 Y2 = true)
    (h1 : eval (aOf Lg c) X1 < eval (aOf Lg c) Y1) (h2 : eval (aOf Lg c) X2 < eval (aOf Lg c) Y2) :
    (pC : ℤ) ≤ eval (aOf Lg c) p ∧ eval (aOf Lg c) p + 4 ≤ pC + 2 * M * N * Lg.nctaid.z ∧
      4 ∣ eval (aOf Lg c) p := by
  have hA := inB_ok hF c
  unfold certC nonneg within at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hY1, hY2⟩, hd8⟩, hx1⟩, hx2⟩, hd4⟩, hr0, hr1⟩ := hc
  subst hY1 hY2
  rw [eval_nP hF c] at h1; rw [eval_mP hF c] at h2
  have bx1 := (Sol.Tc.Poly.ival_sound hA X1).1
  have bx2 := (Sol.Tc.Poly.ival_sound hA X2).1
  set R := sub p (add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP)) (mul X2 nP)) X1))) with hR
  have br := Sol.Tc.Poly.ival_sound hA R
  have hRe : eval (aOf Lg c) R = eval (aOf Lg c) p - (16 * eval (aOf Lg c) (atom 6) +
      2 * (eval (aOf Lg c) (atom 7) * (M * N) + eval (aOf Lg c) X2 * N + eval (aOf Lg c) X1)) := by
    simp only [hR, Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
      eval_mP hF c, eval_nP hF c]
  have h6 := eval_a6 hF c
  obtain ⟨h70, h7z⟩ := eval_a7 hF c
  obtain ⟨q, hq⟩ : (8 : ℤ) ∣ eval (aOf Lg c) X1 := ⟨_, Sol.Tc.Poly.eval_divBy _ hd8⟩
  have hN8 := hF.N8
  have hX1 : eval (aOf Lg c) X1 + 8 ≤ N := by omega
  have hMN : (0 : ℤ) ≤ (M - eval (aOf Lg c) X2 - 1) * N := mul_nonneg (by omega) (by positivity)
  have hZ : (0 : ℤ) ≤ (Lg.nctaid.z - eval (aOf Lg c) (atom 7) - 1) * (M * N) :=
    mul_nonneg (by omega) (by positivity)
  have hP : (0 : ℤ) ≤ eval (aOf Lg c) (atom 7) * (M * N) := mul_nonneg h70 (by positivity)
  have hP2 : (0 : ℤ) ≤ eval (aOf Lg c) X2 * N := mul_nonneg (by omega) (by positivity)
  refine ⟨by nlinarith, by nlinarith, ⟨_, Sol.Tc.Poly.eval_divBy _ hd4⟩⟩

/-- A thread's write runs only where its branch's test fails; there, in C. -/
theorem runs_at {c : Fin Lg.nctaid.size} {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all (mvL Lg c) i)
    {a : Nat} (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    sw.width = .w32 ∧ (pC : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) + 4 ≤ pC + 2 * M * N * Lg.nctaid.z ∧ a % 4 = 0 := by
  obtain ⟨b, hb, hbv, hw, -, hall⟩ := w_all_facts h
  obtain ⟨p, X1, Y1, X2, Y2, hp, hg, hc⟩ := hall i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  have hA := inB_ok hF c
  rw [evalV_of (conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hp)] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  have hgB : gB (aOf Lg c) i.val (gsE.getD b .unknown) = false := by
    rw [← bv_mvOf _ _ hb]; exact hbv
  simp only [gB, hg, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hgB
  obtain ⟨h1, h2, h3⟩ := certC_eval hF c hc hgB.1 hgB.2
  rw [ha] at h1 h2 h3
  exact ⟨hw, h1, h2, by omega⟩

/-- A copy that reads, reads the A or the B tensor. -/
theorem reads_in {c : Fin Lg.nctaid.size} {i : Fin 128} {a : Nat} {w : Width} (h : R_env (aOf Lg c) i a w) :
    w = .w16 ∧ (((pA : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pA + 1024 * M * Lg.nctaid.z) ∨
      ((pB : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pB + 1024 * N * Lg.nctaid.z)) := by
  obtain ⟨rfl, q, hq, hsz, cc, hcc, rfl⟩ := h
  have hA := inB_ok hF c
  refine ⟨rfl, ?_⟩
  have hok := List.all_eq_true.mp (thOK_at i.isLt).2 q hq
  unfold szN at hsz
  rcases hcp : cpaCmp i.val q with _ | ⟨X, Y⟩
  · rw [hcp] at hsz; simp at hsz
  rw [hcp] at hsz hok
  have hlt : eval (aOf Lg c) X < eval (aOf Lg c) Y := by
    simp only at hsz; split_ifs at hsz with h; · exact h
  simp only at hok
  unfold certAB nonneg within at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨hx, hok⟩ := hok
  have bx := (Sol.Tc.Poly.ival_sound hA X).1
  have hs : (srcN (aOf Lg c) i.val q : ℤ) = max (eval (aOf Lg c) (srcP i.val q)) 0 := by
    simp only [srcN]; omega
  obtain ⟨h70, h7z⟩ := eval_a7 hF c
  push_cast
  rcases hok with ⟨rfl, hr0, hr1⟩ | ⟨rfl, hr0, hr1⟩
  · rw [eval_mP hF c] at hlt
    have br := Sol.Tc.Poly.ival_sound hA
      (sub (srcP i.val q) (add (scale 16 (atom 4)) (scale 1024 (add (mul (atom 7) mP) X))))
    simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
      eval_mP hF c] at br
    have h4 := eval_a4 hF c
    have hZ : (0 : ℤ) ≤ (Lg.nctaid.z - eval (aOf Lg c) (atom 7) - 1) * M := mul_nonneg (by omega) (by positivity)
    have hP : (0 : ℤ) ≤ eval (aOf Lg c) (atom 7) * M := mul_nonneg h70 (by positivity)
    have hS0 : 0 ≤ eval (aOf Lg c) (srcP i.val q) := by nlinarith
    rw [max_eq_left hS0] at hs
    left; constructor <;> nlinarith
  · rw [eval_nP hF c] at hlt
    have br := Sol.Tc.Poly.ival_sound hA
      (sub (srcP i.val q) (add (scale 16 (atom 5)) (scale 1024 (add (mul (atom 7) nP) X))))
    simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
      eval_nP hF c] at br
    have h5 := eval_a5 hF c
    have hZ : (0 : ℤ) ≤ (Lg.nctaid.z - eval (aOf Lg c) (atom 7) - 1) * N := mul_nonneg (by omega) (by positivity)
    have hP : (0 : ℤ) ≤ eval (aOf Lg c) (atom 7) * N := mul_nonneg h70 (by positivity)
    have hS0 : 0 ≤ eval (aOf Lg c) (srcP i.val q) := by nlinarith
    rw [max_eq_left hS0] at hs
    right; constructor <;> nlinarith

/-- The C tensor's end. -/
abbrev Cend : ℤ := pC + 2 * M * N * Lg.nctaid.z

theorem grid_rsi
    (hregA : (pA : ℤ) + 1024 * M * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 1024 * N * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (M := M) (N := N) (pC := pC))) :
    GridReadsSeeInitial (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun c i => W_all (mvL Lg c) i)
      (fun c i => R_env (aOf Lg c) i) := by
  intro c₁ i₁ sw a_w hsw hr c₂ i₂ a_r w_r hR
  obtain ⟨hw, h1, h2, -⟩ := runs_at hF hsw hr
  obtain ⟨rfl, hin⟩ := reads_in hF hR
  have e4 : sw.width.bytes = 4 := by rw [hw]; rfl
  have e2 : Width.w16.bytes = 2 := rfl
  rw [e4, e2]
  have hout : (a_r : ℤ) + 2 ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ a_r := by
    simp only [Cend] at hregA hregB ⊢; omega
  simp only [Cend] at hout hcut
  refine ⟨by omega, fun y cl hy ho => ?_⟩
  simp only [Mem.overlaps, decide_eq_true_eq] at ho
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := ho
  have h5' : ((y : Nat) : ℤ) < (a_w : ℤ) + 4 := by exact_mod_cast h5
  have h6' : (a_w : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h6
  have h7' : ((y : Nat) : ℤ) < (a_r : ℤ) + 2 := by exact_mod_cast h7
  have h8' : (a_r : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h8
  have := hcut y cl hy
  omega

theorem grid_one :
    GridOneWriter (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun c i => W_all (mvL Lg c) i) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ ⟨ho1, ho2⟩
  obtain ⟨hw₁, -, -, ha₁⟩ := runs_at hF h₁ hr₁
  obtain ⟨hw₂, -, -, ha₂⟩ := runs_at hF h₂ hr₂
  have e1 : sw₁.width.bytes = 4 := by rw [hw₁]; rfl
  have e2 : sw₂.width.bytes = 4 := by rw [hw₂]; rfl
  exact ⟨by omega, by rw [hw₁, hw₂]⟩

end

theorem grid_w8 : ∀ (c : Fin Lg.nctaid.size) (i : Fin 128), ∀ sw ∈ W_all (mvL Lg c) i, sw.width.bytes ≤ 8 := by
  intro c i sw h
  obtain ⟨-, -, -, hw, -⟩ := w_all_facts (c := c) h
  rw [hw]; decide

/-- The GEMM's grid theorem on a launch with partial edge tiles: once every thread of every CTA
has finished, global memory's cells are disjoint, every output write's cell holds a value agreeing
with its symbolic value, and every other cell outside the writes holds what it held at launch. -/
theorem gemm_grid (hF : LaunchE Lg M N pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (c : Fin Lg.nctaid.size) o q cc, o < 128 → q ∈ cpaPos → szN (aOf Lg c) o q = 16 → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 1024 * M * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 1024 * N * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (M := M) (N := N) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (M := M) (N := N) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin Lg.nctaid.size) (i : Fin 128) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ W_all (mvL Lg c) i → sw.RunsAt (envV Lg M₀ c i) M₀ a →
      ∃ (c' : Fin Lg.nctaid.size) (i' : Fin 128) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ W_all (mvL Lg c') i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV Lg M₀ c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV Lg M₀ c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ (fun c i => envV Lg M₀ c i) (fun c i => W_all (mvL Lg c) i) a →
      g_f.global.rd a = M₀.rd a) :=
  sgrid_finished_finalMem_sound_of_noClc (envV := fun c i => envV Lg M₀ c i)
    (allW := fun c i => W_all (mvL Lg c) i)
    (allR := fun c i => R_env (aOf Lg c) i) _ (fun c => gemmCtaFull (c := c) hF hM16 (hMb c))
    (fun c loc hl op hop => by
      obtain ⟨src, dst, size, m, t, g, rfl⟩ := hl op hop
      rfl)
    regs hdisj hle8 (grid_rsi hF hregA hregB hcut) (grid_one hF) grid_w8 hrun hfin

end Sol.TcK512.GemmGridE
