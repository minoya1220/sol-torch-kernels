import Sol.TcAnyM.GridW2T

/-! # The GEMM launch's grid theorem for `T` tiles

Global writes happen only at the four output stores; each is 32-bit, unguarded and in the C tensor
(`out_factsT`), and every copy reads A or B (`reads_inT`, K = 64 T). With the CTA obligation
`gemmCtaFullT` this gives `sgrid_finished_finalMem_sound_of_noClc` for the launch (`gemm_gridT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StepVal

set_option linter.unusedSectionVars false

/-- A copy's key: a copy site and an occurrence at most `T - 3`. -/
theorem cp_keyT {T c : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1000) (hc : c < n_cp T) :
    ∃ s n, keyF T (pos_cp c) = some (.cpa, s, some n) ∧ n + 3 ≤ T := by
  by_cases hc16 : c < 16
  · have hp := List.all_eq_true.mp preCpOK_ok c (List.mem_range.mpr hc16)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have hpos : pos_cp c = pre_cp.getD c 0 := by unfold pos_cp; simp [hc16]
    refine ⟨(cpSite (c / 8 % 3) (c % 8)).1, 0, ?_, by omega⟩
    rw [hpos, keyF_lt hp.1, hp.2]; rfl
  · have hT8 : n_cp T = 8 * T := rfl
    set p := (c - 16) / 8 with hpdef
    set ch := (c - 16) % 8 with hchdef
    have hch : ch < 8 := Nat.mod_lt _ (by omega)
    have ht := List.all_eq_true.mp tripCpOK_ok ch (List.mem_range.mpr hch)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    have hpos : pos_cp c = 846 + 578 * p + trip_cp.getD ch 0 := by
      unfold pos_cp; simp only [hc16, ite_false, hpdef, hchdef]
    refine ⟨loopCp.getD ch 0, p, ?_, by omega⟩
    rw [hpos, keyF_trip (by omega) (by unfold barLast; omega),
      show (846 + 578 * p + trip_cp.getD ch 0 - 846) % 578 = trip_cp.getD ch 0 by omega,
      show (846 + 578 * p + trip_cp.getD ch 0 - 846) / 578 = p by omega, ht.2]
    simp

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section Grid
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT Lg T pA pB pC)

include hF in
theorem evalT_mP (c : Fin Lg.nctaid.size) : eval (aOfT Lg T c) mP = Lg.nctaid.x := by
  have := (dim3_pos_lt c.isLt).1
  simp only [mP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOfT]; omega

include hF in
theorem evalT_nP (c : Fin Lg.nctaid.size) : eval (aOfT Lg T c) nP = Lg.nctaid.y := by
  have := (dim3_pos_lt c.isLt).2.1
  simp only [nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOfT]; omega

include hF in
theorem evalT_zP (c : Fin Lg.nctaid.size) : eval (aOfT Lg T c) zP = Lg.nctaid.z := by
  have := (dim3_pos_lt c.isLt).2.2
  simp only [zP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOfT]; omega

include hF in
theorem evalT_a4 (c : Fin Lg.nctaid.size) : 16 * aOfT Lg T c 4 = pA := by
  have h := intAt_ofT hF (off := 0) (w := .w64) (z := pA) rfl
  have := hF.pA16
  simp only [aOfT, h, Option.getD_some]; omega

include hF in
theorem evalT_a5 (c : Fin Lg.nctaid.size) : 16 * aOfT Lg T c 5 = pB := by
  have h := intAt_ofT hF (off := 32) (w := .w64) (z := pB) rfl
  have := hF.pB16
  simp only [aOfT, h, Option.getD_some]; omega

include hF in
theorem evalT_a6 (c : Fin Lg.nctaid.size) : 16 * aOfT Lg T c 6 = pC := by
  have h := intAt_ofT hF (off := 64) (w := .w64) (z := pC) rfl
  have := hF.pC16
  simp only [aOfT, h, Option.getD_some]; omega

include hF in
theorem evalT_endA (c : Fin Lg.nctaid.size) :
    eval (aOfT Lg T c) endA = pA + 8192 * Lg.nctaid.x * Lg.nctaid.z * T := by
  have h3 := hF.T3
  simp only [endA, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_const, evalT_mP hF c, evalT_zP hF c]
  rw [evalT_a4 hF c]
  simp only [aOfT]; push_cast [Nat.cast_sub h3]; ring

include hF in
theorem evalT_endB (c : Fin Lg.nctaid.size) :
    eval (aOfT Lg T c) endB = pB + 8192 * Lg.nctaid.y * Lg.nctaid.z * T := by
  have h3 := hF.T3
  simp only [endB, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_const, evalT_nP hF c, evalT_zP hF c]
  rw [evalT_a5 hF c]
  simp only [aOfT]; push_cast [Nat.cast_sub h3]; ring

include hF in
/-- A polynomial in C, at the CTA's symbol values. -/
theorem inCT_eval (c : Fin Lg.nctaid.size) {p : Sol.Tc.Poly.Poly} (hc : inCT p = true) :
    (pC : ℤ) ≤ eval (aOfT Lg T c) p ∧
      eval (aOfT Lg T c) p + 4 ≤ pC + 8192 * Lg.nctaid.x * Lg.nctaid.y * Lg.nctaid.z ∧
      4 ∣ eval (aOfT Lg T c) p := by
  have hA := inB_okT hF c
  unfold inCT at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd, h1⟩, h2⟩ := hc
  have b1 := (Sol.Tc.Poly.ival_sound hA (sub p (scale 16 (atom 6)))).1
  have b2 := (Sol.Tc.Poly.ival_sound hA
    (sub (add (scale 16 (atom 6)) (scale 8192 (mul (mul mP nP) zP))) (add p (const 4)))).1
  simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_const, Sol.Tc.Poly.eval_atom, evalT_mP hF c, evalT_nP hF c, evalT_zP hF c] at b1 b2
  rw [evalT_a6 hF c] at b1 b2
  refine ⟨by omega, by nlinarith, ⟨_, Sol.Tc.Poly.eval_divBy _ hd⟩⟩

variable {Z B9 : Nat} (hz : Lg.nctaid.z ≤ Z) (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hF hM hT0 hm hT h4 in
/-- Where an output write runs: in the C tensor, 4-aligned, 32 bits. -/
theorem runs_atT {c : Fin Lg.nctaid.size} {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_allT M T T0 m i)
    {a : Nat} (hr : sw.RunsAt (envT Lg M₀ c M T T0 m i) M₀ a) :
    sw.width = .w32 ∧ (pC : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) + 4 ≤ pC + 8192 * Lg.nctaid.x * Lg.nctaid.y * Lg.nctaid.z ∧
      a % 4 = 0 := by
  obtain ⟨k, hk⟩ := hWc_okT M T T0 m i sw h
  obtain ⟨hw, -, hall⟩ := out_factsT hM hT0 hm hT h4 hk
  obtain ⟨p, hp, hc⟩ := hall i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  have hA := inB_okT hF c
  rw [evalV_of (conc_okT hF M₀ c M T0 m i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hp)] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  obtain ⟨h1, h2, h3⟩ := inCT_eval hF c hc
  rw [ha] at h1 h2 h3
  exact ⟨hw, h1, h2, by omega⟩

include hF hz h9 hok hM hT0 hm hT h4 in
/-- The copies read the A or the B tensor. -/
theorem reads_inT {c : Fin Lg.nctaid.size} {o : Fin 128} {a : Nat} {w : Width}
    (h : R_envT Lg M₀ c M T o a w) :
    w = .w16 ∧ (((pA : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pA + 8192 * Lg.nctaid.x * Lg.nctaid.z * T) ∨
      ((pB : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pB + 8192 * Lg.nctaid.y * Lg.nctaid.z * T)) := by
  have h9' : 9 ≤ T := by omega
  obtain ⟨rfl, q, ⟨cp, hcpn, rfl⟩, cc, hcc, rfl⟩ := h
  obtain ⟨s, n, hk, hn⟩ := cp_keyT h9' h4 hcpn
  obtain ⟨s', n', D, S, z, hk', hl, -⟩ := cp_entry hM h9' h4 hcpn
  rw [hk] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq] at hk'
  obtain ⟨-, rfl, rfl⟩ := hk'
  obtain ⟨v, hv, h0, -, -, hab, -⟩ := cell_valT hF hz h9 hok M₀ c M T0 m o hl (by unfold Nmx; omega)
  obtain ⟨-, -, hmw, hf⟩ := cpaX_P M hl
  have hgr : S.evalVal (gridEnvV Lg 128 c o) M₀ = some (.int v) := by
    rw [← hv]
    exact (evalVal_noWarp M₀ (fun v hv => envT_nonwarp Lg M₀ c M T T0 m o v (by
      intro s p mm he; rw [he] at hv; simp [isWarpV] at hv)) hf hmw).symm
  have hsq : (srcQ Lg M₀ c M T o (pos_cp cp) : ℤ) = v := by
    unfold srcQ
    rw [cnt_cp h9' hcpn]
    unfold srcV cpEnt
    rw [hk]
    simp only [hl, Option.bind_some, hgr]
    omega
  refine ⟨rfl, ?_⟩
  push_cast
  rw [hsq]
  have h93 : aOfT Lg T c 9 = (T : Int) - 3 := rfl
  have hT3 : 3 ≤ T := hF.T3
  unfold inABv at hab
  rw [h93, evalT_endA hF c, evalT_endB hF c] at hab
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [evalT_a4 hF c] at h1
    left; constructor <;> push_cast [Nat.cast_sub hT3] at h2 <;> omega
  · rw [evalT_a5 hF c] at h1
    right; constructor <;> push_cast [Nat.cast_sub hT3] at h2 <;> omega

/-- The C tensor's bytes. -/
abbrev CendT (Lg : Launch 𝕜) (pC : Nat) : ℤ := pC + 8192 * Lg.nctaid.x * Lg.nctaid.y * Lg.nctaid.z

include hF hz h9 hok hM hT0 hm hT h4 in
theorem grid_rsiT
    (hregA : (pA : ℤ) + 8192 * Lg.nctaid.x * Lg.nctaid.z * T ≤ pC ∨ CendT Lg pC ≤ pA)
    (hregB : (pB : ℤ) + 8192 * Lg.nctaid.y * Lg.nctaid.z * T ≤ pC ∨ CendT Lg pC ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ CendT Lg pC ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ CendT Lg pC)) :
    GridReadsSeeInitial (m := Lg.nctaid.size) M₀ (fun c i => envT Lg M₀ c M T T0 m i) (fun _ i => W_allT M T T0 m i)
      (fun c i => R_envT Lg M₀ c M T i) := by
  intro c₁ i₁ sw a_w hsw hr c₂ i₂ a_r w_r hR
  obtain ⟨hw, h1, h2, -⟩ := runs_atT hF hM hT0 hm hT h4 hsw hr
  obtain ⟨rfl, hin⟩ := reads_inT hF hz h9 hok hM hT0 hm hT h4 hR
  have e4 : sw.width.bytes = 4 := by rw [hw]; rfl
  have e2 : Width.w16.bytes = 2 := rfl
  rw [e4, e2]
  have hout : (a_r : ℤ) + 2 ≤ pC ∨ CendT Lg pC ≤ a_r := by
    simp only [CendT] at hregA hregB ⊢; omega
  simp only [CendT] at hout hcut
  refine ⟨by omega, fun y cl hy ho => ?_⟩
  simp only [Mem.overlaps, decide_eq_true_eq] at ho
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := ho
  have h5' : ((y : Nat) : ℤ) < (a_w : ℤ) + 4 := by exact_mod_cast h5
  have h6' : (a_w : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h6
  have h7' : ((y : Nat) : ℤ) < (a_r : ℤ) + 2 := by exact_mod_cast h7
  have h8' : (a_r : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h8
  have := hcut y cl hy
  omega

include hF hM hT0 hm hT h4 in
theorem grid_oneT :
    GridOneWriter (m := Lg.nctaid.size) M₀ (fun c i => envT Lg M₀ c M T T0 m i) (fun _ i => W_allT M T T0 m i) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ ⟨ho1, ho2⟩
  obtain ⟨hw₁, -, -, ha₁⟩ := runs_atT hF hM hT0 hm hT h4 h₁ hr₁
  obtain ⟨hw₂, -, -, ha₂⟩ := runs_atT hF hM hT0 hm hT h4 h₂ hr₂
  have e1 : sw₁.width.bytes = 4 := by rw [hw₁]; rfl
  have e2 : sw₂.width.bytes = 4 := by rw [hw₂]; rfl
  exact ⟨by omega, by rw [hw₁, hw₂]⟩

include hM hT0 hm hT h4 in
theorem grid_w8T : ∀ (_ : Fin Lg.nctaid.size) (i : Fin 128), ∀ sw ∈ W_allT M T T0 m i, sw.width.bytes ≤ 8 := by
  intro _ i sw h
  obtain ⟨k, hk⟩ := hWc_okT M T T0 m i sw h
  rw [(out_factsT hM hT0 hm hT h4 hk).1]; decide

end Grid

end Sol.TcAnyM.ThreadM

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open Sol.Tc.Gemm (body)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The GEMM's grid theorem for `T = T0 + 3m` k-tiles (K = 64 T, `12 ≤ T ≤ 1000`): for a launch within a
copy-cell box (`CovT`), once every thread of every CTA has finished, the final memory is the trace's
writes, each at its address, and the rest is the initial memory. What it takes: global 16-bit loads fit
16 bits, the copies' sources hold finite bf16 values, memory's cells are disjoint and at most 8 bytes, A
and B lie outside C, and no initial cell straddles C's edge. -/
theorem gemm_gridT {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT Lg T pA pB pC)
    {Z B9 : Nat} (hz : Lg.nctaid.z ≤ Z) (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true)
    {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
    (h4 : T ≤ 1000)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (c : Fin Lg.nctaid.size) (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 8192 * Lg.nctaid.x * Lg.nctaid.z * T ≤ pC ∨ CendT Lg pC ≤ pA)
    (hregB : (pB : ℤ) + 8192 * Lg.nctaid.y * Lg.nctaid.z * T ≤ pC ∨ CendT Lg pC ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ CendT Lg pC ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ CendT Lg pC))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin Lg.nctaid.size) (i : Fin 128) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ W_allT M T T0 m i → sw.RunsAt (envT Lg M₀ c M T T0 m i) M₀ a →
      ∃ (c' : Fin Lg.nctaid.size) (i' : Fin 128) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ W_allT M T T0 m i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envT Lg M₀ c' M T T0 m i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envT Lg M₀ c' M T T0 m i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ (fun c i => envT Lg M₀ c M T T0 m i) (fun _ i => W_allT M T T0 m i) a →
      g_f.global.rd a = M₀.rd a) :=
  sgrid_finished_finalMem_sound_of_noClc (envV := fun c i => envT Lg M₀ c M T T0 m i)
    (allW := fun _ i => W_allT M T T0 m i) (allR := fun c i => R_envT Lg M₀ c M T i) _
    (fun c => gemmCtaFullT (c := c) hF hz h9 hok hM hT0 hm hT h4 hM16 (hMb c))
    (fun c loc hl op hop => by
      obtain ⟨src, dst, size, mm, t, g, rfl⟩ := hl op hop
      rfl)
    regs hdisj hle8 (grid_rsiT hF hz h9 hok hM hT0 hm hT h4 hregA hregB hcut) (grid_oneT hF hM hT0 hm hT h4)
    (grid_w8T hM hT0 hm hT h4) hrun hfin

end Sol.TcAnyM.ThreadM
