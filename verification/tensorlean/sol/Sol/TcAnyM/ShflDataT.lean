import Sol.TcAnyM.LdDataT
import Sol.TcAnyM.BaseM
import Sol.TcAnyM.OneRunM
import Reconstruct.FootprintCertExt

/-! # The shuffle data fact, for T tiles

The body's one shuffle broadcasts 0 within each warp. The run's continuation at step 4134 holds no
place of the shuffle, and no step brings one back (`runT_avoid`), so a thread at the shuffle stands
before step 4134 and before the last barrier; then every lane of its warp waits at it and none has
exited, and lane 0's operand reads as 0, the valuation's value of the shuffle's result
(`shfl_dataT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.TcAnyM
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## The shuffle's place: before step 4134

The body's one shuffle lies in its first half (path `0 :: _`), and the run's continuation at step 4134
holds only places of the second half. A step only replaces a place by places below it, so after step
4134 no place of the run is the shuffle (`shfl_lt`), and a thread at the shuffle stands before the last
barrier. -/

/-- The instructions of a statement, by their paths below `q`, with their sites. -/
def instrPaths : Stmt → List Nat → List (List Nat × Nat)
  | .instr gi, q => [(q, gi.site)]
  | .seq a b, q => instrPaths a (q ++ [0]) ++ instrPaths b (q ++ [1])
  | .ite _ a b, q => instrPaths a (q ++ [1]) ++ instrPaths b (q ++ [2])
  | .doWhile b _, q => instrPaths b (q ++ [0])
  | _, _ => []

theorem instrPaths_mem : ∀ (p : List Nat) (s : Stmt) (q : List Nat) (gi : GInstr), subAt s p = some (.instr gi) →
    (q ++ p, gi.site) ∈ instrPaths s q := by
  intro p
  induction p with
  | nil => intro s q gi h; simp only [subAt, Option.some.injEq] at h; subst h; simp [instrPaths]
  | cons i p ih =>
    intro s q gi h
    cases s with
    | seq a b =>
      rcases i with _ | _ | i
      · have := ih a (q ++ [0]) gi (by simpa [subAt] using h)
        simp only [instrPaths, List.mem_append]; left; simpa using this
      · have := ih b (q ++ [1]) gi (by simpa [subAt] using h)
        simp only [instrPaths, List.mem_append]; right; simpa using this
      · simp [subAt] at h
    | ite g a b =>
      rcases i with _ | _ | _ | i
      · simp [subAt] at h
      · have := ih a (q ++ [1]) gi (by simpa [subAt] using h)
        simp only [instrPaths, List.mem_append]; left; simpa using this
      · have := ih b (q ++ [2]) gi (by simpa [subAt] using h)
        simp only [instrPaths, List.mem_append]; right; simpa using this
      · simp [subAt] at h
    | doWhile b c =>
      rcases i with _ | i
      · have := ih b (q ++ [0]) gi (by simpa [subAt] using h)
        simp only [instrPaths]; simpa using this
      · simp [subAt] at h
    | _ => simp [subAt] at h

/-- The paths of the body's instructions at the shuffle's site. -/
def shflPaths : List (List Nat) :=
  ((instrPaths body []).filter (·.2 == Sol.TcKS.GemmRun.shflSite)).map (·.1)

theorem shflPaths_eq : shflPaths = [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]] := by decide +kernel

/-- A place that holds no path of the shuffle below it. -/
def avoidF : Frame → Bool
  | .sub p => shflPaths.all fun P => !(p.isPrefixOf P)
  | .test p => shflPaths.all fun P => !(p.isPrefixOf P)
  | .skip => true

theorem avoid_sub_child {p : List Nat} (i : Nat) (h : avoidF (.sub p) = true) : avoidF (.sub (p ++ [i])) = true := by
  simp only [avoidF, List.all_eq_true, Bool.not_eq_true'] at h ⊢
  intro P hP
  have := h P hP
  cases hb : (p ++ [i]).isPrefixOf P
  · rfl
  · exfalso
    have h1 := (List.isPrefixOf_iff_prefix).mp hb
    have h2 : p <+: P := (List.prefix_append p [i]).trans h1
    rw [(List.isPrefixOf_iff_prefix).mpr h2] at this; cases this

theorem avoid_test {p : List Nat} (h : avoidF (.sub p) = true) : avoidF (.test p) = true := by
  simpa [avoidF] using h

theorem avoid_sub_of_test {p : List Nat} (h : avoidF (.test p) = true) : avoidF (.sub p) = true := by
  simpa [avoidF] using h

/-- A step keeps every place clear of the shuffle. -/
theorem ctstep_avoid {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    {c c' : CSt} {r : PureExecResult} (h : ctstep body iexec dec c = some (c', r)) (ha : c.fr.all avoidF = true) :
    c'.fr.all avoidF = true := by
  unfold ctstep at h
  split at h
  · cases h
  obtain ⟨fr, regs, ex⟩ := c
  simp only at h ha
  cases fr with
  | nil => simp at h
  | cons f k =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨hf, hk⟩ := ha
    simp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hk
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
      simp only [List.all_cons, Bool.and_eq_true]; exact ⟨avoid_sub_child 0 hf, avoid_sub_child 1 hf, hk⟩
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
        simp only [List.all_cons, Bool.and_eq_true]; exact ⟨avoid_sub_child 1 hf, hk⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
        simp only [List.all_cons, Bool.and_eq_true]; exact ⟨avoid_sub_child 2 hf, hk⟩
      · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
        simp only [List.all_cons, Bool.and_eq_true]; exact ⟨avoid_sub_of_test hf, hk⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
        simp only [List.all_cons, Bool.and_eq_true]; exact ⟨rfl, hk⟩
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
      simp only [List.all_cons, Bool.and_eq_true]; exact ⟨avoid_sub_child 0 hf, avoid_test hf, hk⟩
    · split at h
      · cases h
      · unfold ctinstr at h
        split at h
        · cases h
        · split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hk
            · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hk
    · cases h

theorem cstepN_avoid {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool} :
    ∀ (n : Nat) (c c' : CSt), cstepN body iexec dec n c = some c' → c.fr.all avoidF = true → c'.fr.all avoidF = true
  | 0, c, c', h, ha => by simp only [cstepN, Option.some.injEq] at h; rw [← h]; exact ha
  | n + 1, c, c', h, ha => by
    simp only [cstepN] at h
    split at h
    · rename_i c1 r1 h1
      exact cstepN_avoid n c1 c' h (ctstep_avoid h1 ha)
    · cases h

theorem s4134_avoid : s4134.fr.all avoidF = true := by
  rw [← Sol.TcAnyS.K.base_rel.1]
  decide +kernel

/-- From step 4134 on, every place of the run is clear of the shuffle. -/
theorem runT_avoid {M T T0 m k : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1000) (hk : 4134 ≤ k) {c : CSt}
    (hc : runT M T T0 m k = some c) : c.fr.all avoidF = true := by
  have h0 := preW_sound (M := M) (stwExt m (stwOf T0)) h9 (by omega) pre_4134
  unfold runT at hc
  rw [show k = 4134 + (k - 4134) by omega, cstepN_add, h0, Option.bind_some] at hc
  exact cstepN_avoid _ _ _ hc s4134_avoid

/-- The run reaches the shuffle only before step 4134. -/
theorem shfl_lt {M T T0 m k : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1000) {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest)
    (hsite : gi.site = Sol.TcKS.GemmRun.shflSite) : k < 4134 := by
  by_contra hk
  rw [gemmST_eq] at hs
  cases hr : runT M T T0 m k with
  | none => rw [hr] at hs; cases hs
  | some c =>
    rw [hr, Option.bind_some] at hs
    have ha := runT_avoid h9 h4 (by omega) hr
    unfold cdecode at hs
    cases hm : c.fr.mapM (Frame.dec body) with
    | none => rw [hm] at hs; cases hs
    | some l =>
      rw [hm, Option.map_some, Option.some.injEq] at hs
      rw [← hs] at hc
      simp only at hc
      cases hfr : c.fr with
      | nil => rw [hfr] at hm; simp at hm; rw [hm] at hc; cases hc
      | cons f fs =>
        rw [hfr] at hm ha
        obtain ⟨st, l', hst, -, hl⟩ := mapM_cons_some hm
        rw [hl] at hc
        simp only [List.cons.injEq] at hc
        rw [hc.1] at hst
        simp only [List.all_cons, Bool.and_eq_true] at ha
        cases f with
        | sub p =>
          have hmem := instrPaths_mem p body [] gi hst
          have hp : p ∈ shflPaths := by
            simp only [shflPaths, List.mem_map, List.mem_filter, beq_iff_eq]
            exact ⟨(p, gi.site), ⟨by simpa using hmem, hsite⟩, rfl⟩
          have := ha.1
          simp only [avoidF, List.all_eq_true, Bool.not_eq_true'] at this
          have h2 := this p hp
          rw [(List.isPrefixOf_iff_prefix).mpr (List.prefix_refl p)] at h2; cases h2
        | test p =>
          simp only [Frame.dec] at hst
          split at hst <;> cases hst
        | skip => simp [Frame.dec] at hst

/-- Before step 4134 a place is before the last barrier. -/
theorem ph_lt_4134 {T k : Nat} (h9 : 9 ≤ T) (hk : k < 4134) : phT T k < n_bar T := by
  have hnb : n_bar T = T + 4 := by unfold n_bar; omega
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  have hb3 : pos_bar T (T + 3) = barLast T + 1273 := by
    rw [pos_bar_tail h9 (j := 3) (by omega)]; simp [tail_bar]
  have hb2 : pos_bar T (T + 2) = barLast T + 1213 := by
    rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
  have hp : phT T (pos_bar T (T + 3)) = T + 3 :=
    ph_eq (p := T + 2) h9 (by omega) (by omega) (le_of_eq rfl)
  have := cntT_mono (· == .bar) T (show k ≤ pos_bar T (T + 3) by omega)
  unfold phT at hp
  unfold phT; omega

/-- Every shuffle of the body is at its site. -/
def shflSiteOKT : Bool := (flat body).all fun g => !Sol.TcKS.GemmRun.isShfl g.instr || g.site == Sol.TcKS.GemmRun.shflSite

theorem shflSiteOKT_ok : shflSiteOKT = true := by decide +kernel

theorem shfl_siteT {g : GInstr} (hm : g ∈ flat body) (hs : Sol.TcKS.GemmRun.isShfl g.instr = true) :
    g.site = Sol.TcKS.GemmRun.shflSite := by
  have := List.all_eq_true.mp shflSiteOKT_ok g hm
  simp only [hs, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem pairs_shflT {i : Instr} {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c m : Operand B32}
    (h : i.pairs (.shfl mode d p a b c m) = true) : Sol.TcKS.GemmRun.isShfl i = true := by
  cases i <;> simp_all [Instr.pairs, Sol.TcKS.GemmRun.isShfl]

section ShflD
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting)
open PtxSem.Symbolic.Reconstruct.FootprintCert (group_mem_waiting group_shfl_fullMask)
open PtxSem.Symbolic.Reconstruct.FootprintCertExt (group_mem_sync_pairs)
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop} {src dst : Fin 128 → Nat → Nat}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- The shuffle data fact for `T` tiles. -/
theorem shfl_dataT
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
      iexT M T0 m s.regs gi = some r →
      SymStmtT L i.val (envT Lg M₀ c M T T0 m i) M₀ (R_env i) TL.K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs
        r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr)
    (k0 : List Stmt) (d : Reg B32) (a : Operand B32) (z : Int)
    (hP : PInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    (hg : g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z)) :
    (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.instr.collective?.isSome = true → g = g0) ∧
    (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ []) ∧
    ∀ (hb : t₀ / 32 * 32 < 128) (i : Fin 128), i.val / 32 = t₀ / 32 → ∀ u,
      envT Lg M₀ c M T T0 m i (.warpValue g0.site 0 0) = some u →
      Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, hb⟩).th.eval a) ∧ u.IntFits .w32 := by
  have h9 : 9 ≤ T := by omega
  have hP' := hP
  obtain ⟨ks, δ, pph, hG⟩ := hP'
  have hcol0 : g0.instr.collective?.isSome = true := by rw [hg]; rfl
  obtain ⟨st₀, hS₀, hcont₀, -, -, -, -⟩ := tinv_atT hG ⟨t₀, ht0⟩ hc0
  have hsc₀ : st₀.cont = .instr g0 :: k0 := by rw [← hcont₀, hc0]
  obtain ⟨-, hmem₀, -⟩ := head_info_T hM hT0 hm hT h4 hS₀ hsc₀
  have hsite : g0.site = Sol.TcKS.GemmRun.shflSite := shfl_siteT hmem₀ (by rw [hg]; rfl)
  have hk4134 : ks ⟨t₀, ht0⟩ < 4134 := shfl_lt h9 h4 hS₀ hsc₀ hsite
  have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
    cases hl : s.laneState t₀ with
    | waiting w => exact ⟨w, rfl⟩
    | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
  obtain ⟨w₀, hl0⟩ := hw0
  obtain ⟨_, g', k', hc', hrun₀, _, hw₀⟩ := laneState_waiting hl0
  rw [hc0] at hc'
  injection hc' with h1 h2
  injection h1 with h3
  subst h3; subst h2
  have hpn : pph < n_bar T := by
    rcases hG.stand ⟨t₀, ht0⟩ with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · rw [← hph]; exact ph_lt_4134 h9 hk4134
    · rw [hrun₀] at hbar; cases hbar
  have hnb : n_bar T = T + 4 := by unfold n_bar; omega
  have hb3 : pos_bar T (T + 3) = barLast T + 1273 := by
    rw [pos_bar_tail h9 (j := 3) (by omega)]; simp [tail_bar]
  have hpb : pos_bar T pph + 1 < endT T := by
    have := pos_bar_mono h9 (show pph ≤ T + 3 by omega) (by omega)
    unfold endT; omega
  -- no lane of the warp has exited, and each has an instruction left
  have hnoex : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ [] := by
    intro t _
    have hkt : ks t ≤ pos_bar T pph + 1 := by
      rcases hG.stand t with ⟨-, hle, -⟩ | ⟨-, hk, -⟩
      · have := hle hpn; omega
      · omega
    refine ⟨fun hex => ?_, fun hnil => ?_⟩
    · rcases hG.stand t with ⟨-, -, hst⟩ | ⟨-, -, hbar⟩
      · rcases hst with h | ⟨hend, -⟩
        · rw [h] at hex; cases hex
        · omega
      · rw [hbar] at hex; cases hex
    · rcases hG.pos t with ⟨-, h0⟩ | ⟨s1, hS1, hcont1, -, -, -, -⟩
      · rw [hnil] at h0; cases h0
      · exact gemmST_ne_nil hM hT0 hm hT h4 hS1 (by omega) (hcont1 ▸ hnil)
  -- every lane of the warp waits at the shuffle
  have hsh : w₀.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) := by rw [hw₀, hg]
  have hz : z % 2 ^ 32 = 2 ^ 32 - 1 := by
    rcases cta_collT hM hT0 hm hT h4 hP ⟨t₀, ht0⟩ g0 k0 hc0 hcol0 with hok | ⟨d', a', z', hg', hz'⟩
    · rcases tcCollOK_cases hok with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ <;> rw [hg] at h <;> cases h
    · rw [hg] at hg'; cases hg'; exact hz'
  have hmask : w₀.mask = some (2 ^ 32 - 1) := by
    rw [hw₀]
    simp only [Waiting.mask, hg, Thread.int?, Thread.eval, Width.bits, Option.map_some]
    rw [hz]; rfl
  have hnoex' : ∀ l < 32, s.laneState (t₀ / 32 * 32 + l) ≠ .exited := by
    intro l hl
    have ht : t₀ / 32 * 32 + l < 128 := by omega
    obtain ⟨hne, hcne⟩ := hnoex ⟨_, ht⟩ (by simp; omega)
    unfold SCTAConfig.laneState
    rw [dif_pos ht]
    simp only
    rw [if_neg (by
      rintro (h | h)
      · exact hne h
      · exact hcne (List.isEmpty_iff.mp h))]
    split <;> (try split) <;> simp
  have hall' := group_shfl_fullMask hgrp hl0 hsh hmask PtxSem.Symbolic.Reconstruct.WarpBfly.testBit_full hnoex'
  have hcol0' : w₀.instr.collective? = some false := by rw [hsh]; rfl
  have hpairs := group_mem_sync_pairs hgrp hl0 hcol0'
  have hcol : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.instr.collective?.isSome = true → g = g0 := by
    intro t ht g k hc hcl
    obtain ⟨w, hw⟩ := hall' (t.val % 32) (Nat.mod_lt _ (by omega))
    have heq : t₀ / 32 * 32 + t.val % 32 = t.val := by omega
    rw [heq] at hw
    have hlt := group_mem_waiting hgrp _ hw
    obtain ⟨ht', g'', k'', hc'', -, -, hw'⟩ := laneState_waiting hlt
    have hfin : (⟨t.val, ht'⟩ : Fin 128) = t := Fin.ext rfl
    rw [hfin, hc] at hc''
    injection hc'' with h1 h2
    injection h1 with h3
    subst h3
    have hpw := hpairs _ hw
    rw [hsh] at hpw
    have hwi : w.instr = g.instr := by simp only at hw'; rw [hw']
    rw [hwi] at hpw
    have hsg : Sol.TcKS.GemmRun.isShfl g.instr = true := pairs_shflT hpw
    obtain ⟨st1, hS1, hcont1, -, -, -, -⟩ := tinv_atT hG t hc
    obtain ⟨-, hmem1, -⟩ := head_info_T hM hT0 hm hT h4 hS1 (by rw [← hcont1, hc])
    exact cta_uniqT hM hT0 hm hT h4 hP t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 (by rw [shfl_siteT hmem1 hsg, hsite])
  refine ⟨hcol, hnoex, fun hb i _ u hu => ?_⟩
  -- lane 0's operand reads as 0
  set tb : Fin 128 := ⟨t₀ / 32 * 32, hb⟩ with htb
  have hbw : tb.val / 32 = t₀ / 32 := by simp only [htb]; omega
  obtain ⟨w, hw⟩ := hall' 0 (by omega)
  simp only [Nat.add_zero] at hw
  obtain ⟨htb', gb, kb, hcb, -, hclb, -⟩ := laneState_waiting (group_mem_waiting hgrp _ hw)
  have hfin : (⟨t₀ / 32 * 32, htb'⟩ : Fin 128) = tb := Fin.ext rfl
  rw [hfin] at hcb
  have hgb := hcol tb hbw gb kb hcb hclb
  subst hgb
  obtain ⟨st1, hS1, hcont1, hr1, hb1, -, -⟩ := tinv_atT hG tb hcb
  have hsc1 : st1.cont = .instr gb :: kb := by rw [← hcont1, hcb]
  have hnb : ∀ tgt, gb.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r1, hie⟩ := iex_someT hM hT0 hm hT h4 hS1 hsc1 hnb
  obtain ⟨-, -, -, hsrc, -⟩ := symStmtT_shfl_inv (hinstr tb _ st1 gb kb r1 hS1 hsc1 hie) hg
  rw [hsite, envT_shflOp] at hsrc
  rw [hsite, envT_shfl, Option.some.injEq] at hu
  subst hu
  obtain ⟨hag, hfit⟩ := (SymRegs.DescribesVal.opnd hr1 hb1 a).direct _ hsrc
  exact ⟨hag, hfit⟩
end ShflD

end Sol.TcAnyM.ThreadM
