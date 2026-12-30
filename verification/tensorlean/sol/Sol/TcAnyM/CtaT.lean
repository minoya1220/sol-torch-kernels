import Sol.TcAnyM.ThreadStepT
import Sol.Tc.MemWin

/-! # The CTA obligations for T tiles: barriers, the cluster barrier, the copies

The K = 512 `GemmCtaG` over the T-tile trace. -/

set_option linter.unusedSectionVars false
namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG Sol.Tc.MemWin
open Sol.Tc.Gemm (body flat)

theorem ph_barT {T p : Nat} (h9 : 9 ≤ T) (hp : p < n_bar T) : phT T (pos_bar T p + 1) = p + 1 := cnt_bar_succ h9 hp

theorem bar_nextT {T p : Nat} (h9 : 9 ≤ T) (hp : p + 1 < n_bar T) : pos_bar T p + 1 ≤ pos_bar T (p + 1) := by
  have := pos_bar_lt h9 (show p < p + 1 by omega) hp; omega

theorem bar_leT {T p : Nat} (h9 : 9 ≤ T) (hp : p < n_bar T) : pos_bar T p < endT T := pos_bar_end h9 hp

theorem ph_endT {T : Nat} (h9 : 9 ≤ T) : phT T (endT T) = n_bar T := by
  unfold phT
  apply cntT_after (n := n_bar T) (pos := pos_bar T) (E := endT T) (fun _ _ a b => pos_bar_lt h9 a b)
    (fun _ h => pos_bar_end h9 h) (fun _ hk => kdF_bar h9 hk) (by unfold n_bar; omega) _ le_rfl
  have := pos_bar_tail h9 (j := 3) (by omega)
  rw [show n_bar T - 1 = T + 3 by unfold n_bar; omega, this]; unfold endT; simp [tail_bar]

theorem bar_succ_ltT {T p : Nat} (h9 : 9 ≤ T) (hp : p < n_bar T) : pos_bar T p + 1 < endT T := by
  have e3 := pos_bar_tail h9 (j := 3) (by omega)
  simp only [tail_bar, List.getD_cons_succ, List.getD_cons_zero] at e3
  rcases Nat.lt_or_ge p (T + 3) with h | h
  · have := pos_bar_lt h9 h (by unfold n_bar; omega); unfold endT; omega
  · obtain rfl : p = T + 3 := by unfold n_bar at hp; omega
    unfold endT; omega

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section C
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat}
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

/-- The invariant sees only shared memory, the barriers and the copies in flight. -/
theorem ginv_congr {ths : Fin 128 → SThread 𝕜} {loc loc' : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) (h1 : loc'.shared = loc.shared)
    (h2 : loc'.bars = loc.bars) (h3 : loc'.inflight = loc.inflight) :
    GInvT L envV M₀ W_all src dst M T T0 m ths loc' ks δ p := by
  obtain ⟨hpos, hle, hgrp, hple, hst, hb0, hbO, hinf, hcells, hepi⟩ := hG
  refine ⟨hpos, hle, hgrp, hple, hst, by rw [h2]; exact hb0, by rw [h2]; exact hbO,
    by rw [h3]; exact hinf, by rw [h1, h3]; exact hcells, by rw [h1]; exact hepi⟩

/-- The cluster barrier's release keeps the invariant. -/
theorem cluster_cta {s : SCTAConfig 𝕜 128} (hP : PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal) :
    PInvT L envV M₀ W_all src dst M T T0 m s.threads s.releaseCluster.sh.toCTALocal := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  exact ⟨ks, δ, p, ginv_congr hG rfl rfl rfl⟩

/-- A thread with status changed to running keeps its thread invariant. -/
theorem tinv_setStatus {tid : Nat} {envV' : Var → Option (Val 𝕜)} {W : List SymGlobalWrite} {k : Nat}
    {ex : SymGlobalWrite → Prop} {st : SThread 𝕜}
    (h : TInv L tid envV' M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) W k ex st) :
    TInv L tid envV' M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) W k ex (SCTAConfig.setStatus st .running) := by
  obtain ⟨s, h1, h2, h3, h4, _, h6⟩ := h
  exact ⟨s, h1, h2, h3, h4, fun h => by simp [SCTAConfig.setStatus] at h, h6⟩

include hM hT0 hm hT h4 in
/-- The barrier's release keeps the invariant: all threads arrived, and they move to the next
phase. -/
theorem bar_cta (hcl : L.clustered = false) {s : SCTAConfig 𝕜 128} {key : Nat × BarId}
    (hP : PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal) (hd : s.barDone L key = true) :
    PInvT L envV M₀ W_all src dst M T T0 m (s.releaseBar L key).threads (s.releaseBar L key).sh.toCTALocal := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hrank : ∀ j, L.rankOf j = 0 := fun j => by simp [Launch.rankOf, hcl]
  simp only [SCTAConfig.barDone, Bool.and_eq_true, Bool.not_eq_true'] at hd
  obtain ⟨hne, hall⟩ := hd
  -- the key is the GEMM's barrier
  have hkey : key = (0, bid0) := by
    by_contra hk
    rw [hG.barsO key hk] at hne
    simp at hne
  subst hkey
  rw [hG.bars0.1] at hall
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.contains_iff_mem] at hall
  -- some warp arrived, so the phase is before the end
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (by simpa using hne)
  obtain ⟨hw4, hwall⟩ := (hG.bars0.2 w).mp hw
  have hp8 : p < n_bar T := by
    have h0 := hwall ⟨w * 32, by omega⟩ (by simp)
    rcases hG.stand ⟨w * 32, by omega⟩ with ⟨-, -, h | ⟨-, h⟩⟩ | ⟨h8, -, -⟩
    · rw [h] at h0; cases h0
    · rw [h] at h0; cases h0
    · exact h8
  -- every thread arrived
  have harr : ∀ j : Fin 128, (s.threads j).th.status = .atBar bid0 ∧ ks j = pos_bar T p + 1 := by
    intro j
    have hj := hall j
    rw [hrank] at hj
    simp only [not_true_eq_false, false_or] at hj
    have hst : (s.threads j).th.status = .atBar bid0 := by
      rcases hj with h | h
      · exfalso
        rcases h with h | h
        · rcases hG.stand j with ⟨hph, -, h' | ⟨he, -⟩⟩ | ⟨-, -, h'⟩
          · rw [h] at h'; cases h'
          · rw [he, ph_endT h9] at hph; omega
          · rw [h] at h'; cases h'
        · have hle : ks j < endT T := by
            rcases hG.stand j with ⟨-, hle, h' | ⟨he, h'⟩⟩ | ⟨-, he, -⟩
            · have := hle hp8; have := bar_leT h9 hp8; omega
            · have := hle hp8; have := bar_leT h9 hp8; omega
            · rw [he]; exact bar_succ_ltT h9 hp8
          rcases hG.pos j with ⟨-, h0⟩ | ⟨s0, hs0, hc0, -⟩
          · rw [h] at h0; cases h0
          · exact gemmST_ne_nil hM hT0 hm hT h4 hs0 hle (by rw [← hc0, h])
      · exact ((hG.bars0.2 _).mp h).2 j rfl
    refine ⟨hst, ?_⟩
    rcases hG.stand j with ⟨-, -, h' | ⟨-, h'⟩⟩ | ⟨-, he, -⟩
    · rw [hst] at h'; cases h'
    · rw [hst] at h'; cases h'
    · exact he
  have hthr : ∀ j, (s.releaseBar L (0, bid0)).threads j = SCTAConfig.setStatus (s.threads j) .running := by
    intro j
    simp [SCTAConfig.releaseBar, (harr j).1, hrank]
  refine ⟨ks, δ, p + 1, ⟨fun j => ?_, hG.le, fun j => ?_, by omega, fun j => ?_, ⟨?_, fun w' => ?_⟩,
    fun key hk => ?_, ?_, ?_, hG.epi⟩⟩
  · rw [hthr]
    rcases hG.pos j with ⟨h0, -⟩ | hT
    · exfalso; have := (harr j).2; omega
    · exact .inr (tinv_setStatus hT)
  · rw [hthr]; exact hG.grp j
  · rw [hthr, (harr j).2]
    left
    exact ⟨ph_barT h9 hp8, fun h => bar_nextT h9 h, .inl rfl⟩
  · show ((upd s.sh.bars (0, bid0) {}) (0, bid0)).count = none
    simp [upd]
  · show w' ∈ ((upd s.sh.bars (0, bid0) {}) (0, bid0)).warps ↔ _
    simp only [upd, if_true, List.not_mem_nil, false_iff, not_and]
    intro hw' hall'
    have := hall' ⟨w' * 32, by omega⟩ (by simp)
    rw [hthr] at this
    simp [SCTAConfig.setStatus] at this
  · show (upd s.sh.bars (0, bid0) {}) key = {}
    simp only [upd, hk, if_false]
    exact hG.barsO key hk
  · exact hG.infl
  · exact hG.cells

theorem kd_cpa {i : Instr} (h : kdOf i = .cpa) : ∃ d s n ss, i = .cpAsync d s n ss := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

/-- `cp.async` adds one copy, uncommitted. -/
theorem exec_cpa_shape {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hk : kdOf i = .cpa) (h : exec L tid i th sh = .next th' sh') :
    ∃ a b c d, sh'.inflight = sh.inflight ++ [.asyncCopy a b c d tid none] := by
  obtain ⟨d, s', n, ss, rfl⟩ := kd_cpa hk
  simp only [exec, withAddr, withCell, withInt, withSome] at h
  (repeat' split at h) <;> (try (cases h; done)) <;>
    (first | (injection h with h1 h2; subst h2; exact ⟨_, _, _, _, rfl⟩) | skip)

include hM hT0 hm hT h4 in
/-- A thread step keeps the copies in flight copies. -/
theorem thread_copies {i : Fin 128} {k : Nat} {ex : SymGlobalWrite → Prop} {st t' : SThread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hT : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k ex st)
    (hloc : CopiesOnly sh.toCTALocal) (hstep : sexec L i.val st sh = some (.next t' sh')) :
    CopiesOnly sh'.toCTALocal := by
  obtain ⟨s, hs, hcs, -⟩ := hT
  obtain ⟨-, hkind⟩ := step_kinds_T hM hT0 hm hT h4 hs hcs hstep
  rcases hkind with ⟨-, -, rfl, -⟩ | ⟨gi, rest, th₁, -, -, -, hok, hex, -, -⟩
  · exact hloc
  · intro op hop
    show ∃ a b c d e f, op = .asyncCopy a b c d e f
    change op ∈ sh'.inflight at hop
    by_cases hA : kdOf gi.instr = .cpa
    · obtain ⟨a, b, c, d, he⟩ := exec_cpa_shape hA hex
      rw [he] at hop
      rcases List.mem_append.mp hop with hop | hop
      · exact hloc op hop
      · simp at hop; exact ⟨_, _, _, _, _, _, hop⟩
    by_cases hC : kdOf gi.instr = .commit
    · rw [kd_commit hC] at hex
      rw [exec_commit hex] at hop
      obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
      obtain ⟨a, b, c, d, e, f, rfl⟩ := hloc op0 hop0
      cases f <;> simp [commitF]
    · rw [exec_inflight hok hA hC hex] at hop
      exact hloc op hop

/-! ## A copy completes -/

theorem afterCopy_shared (sh : CTAShared 𝕜) (j a b size m : Nat) :
    (afterCopy sh j a b size m).toCTALocal.shared = (sh.shared.copy b sh.global a m).zero (b + m) (size - m) := rfl

theorem latest_eq {q q' k : Nat} (hq : IsCp T q) (hq' : IsCp T q') (hqk : q < k) (hqk' : q' < k)
    (hl : LatestT T q k) (hl' : LatestT T q' k) (hkey : keyOfT T q' = keyOfT T q) : q' = q := by
  rcases Nat.lt_trichotomy q q' with h | h | h
  · exact absurd hkey (hl q' hq' h hqk')
  · exact h.symm
  · exact absurd hkey.symm (hl' q hq h hqk)

theorem mem_eraseIdx_of_ne {α : Type} {l : List α} {j : Nat} {x y : α} (hx : x ∈ l) (hj : l[j]? = some y)
    (hne : x ≠ y) : x ∈ l.eraseIdx j := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.mem_eraseIdx_iff_getElem?]
  refine ⟨i, fun he => ?_, List.getElem?_eq_getElem hi⟩
  subst he
  rw [List.getElem?_eq_getElem hi] at hj
  exact hne (Option.some.inj hj)

variable {R_env : Fin 128 → Nat → Width → Prop}

/-- A copy that completes keeps the invariant: its chunk now holds the global data, and the other
chunks' windows are untouched. -/
theorem copy_cta (h9 : 9 ≤ T)
    (hal : ∀ o q, IsCp T q → dst o q % 16 = 0)
    (hdisj : ∀ o q o' q', IsCp T q → IsCp T q' → ¬ (o' = o ∧ keyOfT T q' = keyOfT T q) →
      dst o q + 16 ≤ dst o' q' ∨ dst o' q' + 16 ≤ dst o q)
    (hsal : ∀ o q, IsCp T q → src o q % 16 = 0)
    (hR : ∀ o q c, IsCp T q → c < 8 → R_env o (src o q + 2 * c) .w16)
    {s : SCTAConfig 𝕜 128} {j srcA dstA size mm t : Nat} {g : Option Nat}
    (hP : PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hreads : ∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r)
    (hin : s.sh.inflight[j]? = some (.asyncCopy srcA dstA size mm t g)) :
    PInvT L envV M₀ W_all src dst M T T0 m s.threads (afterCopy s.sh j srcA dstA size mm).toCTALocal := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hmem : AsyncOp.asyncCopy srcA dstA size mm t g ∈ s.sh.inflight := List.mem_of_getElem? hin
  obtain ⟨o, q, hq, hqk, hop, hlat, -⟩ := hG.infl _ hmem
  simp only [opOfT, AsyncOp.asyncCopy.injEq] at hop
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hop
  refine ⟨ks, δ, p, ⟨hG.pos, hG.le, hG.grp, hG.ple, hG.stand, hG.bars0, hG.barsO, fun op hop => ?_,
    fun hpre o' q' hq' hqk' hlat' hnot' => ?_, fun o' q' hq' hqk' => ?_⟩⟩
  rotate_right
  · have := infl_nilT h9 hG (epi_lateT h9 hG hq' hqk')
    rw [this] at hmem; cases hmem
  · exact hG.infl op (List.mem_of_mem_eraseIdx hop)
  · rw [afterCopy_shared, Nat.sub_self]
    by_cases hsame : o' = o ∧ keyOfT T q' = keyOfT T q
    · obtain ⟨rfl, hkey⟩ := hsame
      obtain rfl := latest_eq hq hq' hqk hqk' hlat hlat' hkey
      intro c hc
      have hw := (zero_nil_win (s.sh.shared.copy (dst o' q') s.sh.global (src o' q') 16) (dst o' q')).trans
        (copy_win s.sh.shared s.sh.global (dst o' q') (src o' q'))
      rw [load_win (x := 2 * c) (w := .w16) hw (hal o' q' hq') (hsal o' q' hq') (by simp only [Width.bytes]; omega)]
      exact hreads o' _ _ (hR o' q' c hq' hc)
    · have hd := hdisj o q o' q' hq hq' hsame
      have hw := (zero_nil_win' (s.sh.shared.copy (dst o q) s.sh.global (src o q) 16) hd.symm).trans
        (copy_win_out s.sh.shared s.sh.global (by omega))
      have hnot0 : opOfT src dst T δ o' q' (ks o') ∉ s.sh.inflight := by
        intro hin'
        apply hnot'
        refine mem_eraseIdx_of_ne hin' hin ?_
        intro he
        simp only [opOfT, AsyncOp.asyncCopy.injEq] at he
        obtain ⟨-, hdd, -, -, ht, -⟩ := he
        have ho : o' = o := Fin.ext ht
        subst ho
        omega
      have hc := hG.cells hpre o' q' hq' hqk' hlat' hnot0
      intro c hcc
      rw [load_win (x := 2 * c) (w := .w16) hw (hal o' q' hq') (hal o' q' hq') (by simp only [Width.bytes]; omega)]
      exact hc c hcc

end C
end Sol.TcAnyM.ThreadM
