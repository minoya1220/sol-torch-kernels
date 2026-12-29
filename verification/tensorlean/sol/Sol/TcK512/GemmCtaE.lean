import Sol.TcK512.GemmThreadE
import Sol.Tc.MemZero

/-! # The GEMM's CTA obligations: barriers, the cluster barrier, the copies' shape -/

set_option linter.unusedSectionVars false
namespace Sol.TcK512.GemmCtaE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmPosE Sol.TcK512.GemmInvE Sol.TcK512.GemmThreadE Sol.Tc.MemWin
open Sol.TcK512.GemmPosG (Kd kdOf)
open Sol.TcK512.GemmInvG (barsL cmsL waitsL cpaPos epiStart ph cm lw keyOf Latest bid0)
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section C
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst szs : Fin 128 → Nat → Nat} {mv : Fin 128 → Nat}

/-- The invariant sees only shared memory, the barriers and the copies in flight. -/
theorem ginv_congr {ths : Fin 128 → SThread 𝕜} {loc loc' : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all src dst szs mv ths loc ks δ p) (h1 : loc'.shared = loc.shared)
    (h2 : loc'.bars = loc.bars) (h3 : loc'.inflight = loc.inflight) :
    GInv L envV M₀ W_all src dst szs mv ths loc' ks δ p := by
  obtain ⟨hvar, hpos, hle, hgrp, hple, hst, hb0, hbO, hinf, hcells, hepi⟩ := hG
  refine ⟨hvar, hpos, hle, hgrp, hple, hst, by rw [h2]; exact hb0, by rw [h2]; exact hbO,
    by rw [h3]; exact hinf, by rw [h1, h3]; exact hcells, by rw [h1]; exact hepi⟩

/-- The cluster barrier's release keeps the invariant. -/
theorem cluster_cta {s : SCTAConfig 𝕜 128} (hP : PInv L envV M₀ W_all src dst szs mv s.threads s.sh.toCTALocal) :
    PInv L envV M₀ W_all src dst szs mv s.threads s.releaseCluster.sh.toCTALocal := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  exact ⟨ks, δ, p, ginv_congr hG rfl rfl rfl⟩

/-- A thread with status changed to running keeps its thread invariant. -/
theorem tinv_setStatus {tid : Nat} {envV' : Var → Option (Val 𝕜)} {W : List SymGlobalWrite} {k : Nat}
    {ex : SymGlobalWrite → Prop} {st : SThread 𝕜} {m : Nat}
    (h : TInv L tid envV' M₀ iex (decV m) (gemmSV m) W k ex st) :
    TInv L tid envV' M₀ iex (decV m) (gemmSV m) W k ex (SCTAConfig.setStatus st .running) := by
  obtain ⟨s, h1, h2, h3, h4, _, h6⟩ := h
  exact ⟨s, h1, h2, h3, h4, fun h => by simp [SCTAConfig.setStatus] at h, h6⟩

theorem ph_bar {p : Nat} (hp : p < 12) : ph (barsL.getD p 0 + 1) = p + 1 := by
  interval_cases p <;> decide

theorem bar_next {p : Nat} (hp : p + 1 < 12) : barsL.getD p 0 + 1 ≤ barsL.getD (p + 1) 0 := by
  have : p < 11 := by omega
  interval_cases p <;> decide

theorem ph_late {k : Nat} (hk : kE ≤ k) : ph k = 12 := by
  simp only [kE] at hk
  simp only [ph, barsL, List.filter_cons, List.filter_nil]
  simp [show 312 < k by omega, show 551 < k by omega, show 1221 < k by omega, show 1799 < k by omega, show 2377 < k by omega, show 2955 < k by omega, show 3533 < k by omega, show 4111 < k by omega, show 4631 < k by omega, show 5151 < k by omega, show 5324 < k by omega, show 5384 < k by omega]

theorem bar_le {p : Nat} (hp : p < 12) : barsL.getD p 0 ≤ 5384 := by
  interval_cases p <;> decide

/-- The barrier's release keeps the invariant: all threads arrived, and they move to the next
phase. -/
theorem bar_cta (hcl : L.clustered = false) {s : SCTAConfig 𝕜 128} {key : Nat × BarId}
    (hP : PInv L envV M₀ W_all src dst szs mv s.threads s.sh.toCTALocal) (hd : s.barDone L key = true) :
    PInv L envV M₀ W_all src dst szs mv (s.releaseBar L key).threads (s.releaseBar L key).sh.toCTALocal := by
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
  have hp8 : p < 12 := by
    have h0 := hwall ⟨w * 32, by omega⟩ (by simp)
    rcases hG.stand ⟨w * 32, by omega⟩ with ⟨-, -, h | ⟨-, h⟩⟩ | ⟨h8, -, -⟩
    · rw [h] at h0; cases h0
    · rw [h] at h0; cases h0
    · exact h8
  -- every thread arrived
  have harr : ∀ j : Fin 128, (s.threads j).th.status = .atBar bid0 ∧ ks j = barsL.getD p 0 + 1 := by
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
          · rw [ph_late he] at hph; omega
          · rw [h] at h'; cases h'
        · have hle : ks j < endV (mv j) := by
            have hkE : ks j < kE := by
              rcases hG.stand j with ⟨-, hle, h' | ⟨he, h'⟩⟩ | ⟨-, he, -⟩
              · have := hle hp8; have := bar_le hp8; simp only [kE]; omega
              · have := hle hp8; have := bar_le hp8; simp only [kE]; omega
              · rw [he]; have := bar_le hp8; simp only [kE]; omega
            simp only [endV]; omega
          rcases hG.pos j with ⟨-, h0⟩ | ⟨s0, hs0, hc0, -⟩
          · rw [h] at h0; cases h0
          · exact gemmS_ne_nil (hG.var j) hs0 hle (by rw [← hc0, h])
      · exact ((hG.bars0.2 _).mp h).2 j rfl
    refine ⟨hst, ?_⟩
    rcases hG.stand j with ⟨-, -, h' | ⟨-, h'⟩⟩ | ⟨-, he, -⟩
    · rw [hst] at h'; cases h'
    · rw [hst] at h'; cases h'
    · exact he
  have hthr : ∀ j, (s.releaseBar L (0, bid0)).threads j = SCTAConfig.setStatus (s.threads j) .running := by
    intro j
    simp [SCTAConfig.releaseBar, (harr j).1, hrank]
  refine ⟨ks, δ, p + 1, ⟨hG.var, fun j => ?_, hG.le, fun j => ?_, by omega, fun j => ?_, ⟨?_, fun w' => ?_⟩,
    fun key hk => ?_, ?_, ?_, hG.epi⟩⟩
  · rw [hthr]
    rcases hG.pos j with ⟨h0, -⟩ | hT
    · exfalso; have := (harr j).2; omega
    · exact .inr (tinv_setStatus hT)
  · rw [hthr]; exact hG.grp j
  · rw [hthr, (harr j).2]
    left
    exact ⟨ph_bar hp8, fun h => bar_next h, .inl rfl⟩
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

/-- A thread step keeps the copies in flight copies. -/
theorem thread_copies {i : Fin 128} {k : Nat} {ex : SymGlobalWrite → Prop} {st t' : SThread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hm : mv i < 16) (hT : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k ex st)
    (hloc : CopiesOnly sh.toCTALocal) (hstep : sexec L i.val st sh = some (.next t' sh')) :
    CopiesOnly sh'.toCTALocal := by
  obtain ⟨s, hs, hcs, -⟩ := hT
  obtain ⟨-, hkind⟩ := step_kinds hm hs hcs hstep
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

theorem latest_eq {q q' k : Nat} (hq : q ∈ cpaPos) (hq' : q' ∈ cpaPos) (hqk : q < k) (hqk' : q' < k)
    (hl : Latest q k) (hl' : Latest q' k) (hkey : keyOf q' = keyOf q) : q' = q := by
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

/-- A copy that completes keeps the invariant: its chunk now holds the global data, or zeros for
a copy of source size 0, and the other chunks' windows are untouched. -/
theorem copy_cta
    (hal : ∀ o q, q ∈ cpaPos → dst o q % 16 = 0)
    (hdisj : ∀ o q o' q', q ∈ cpaPos → q' ∈ cpaPos → ¬ (o' = o ∧ keyOf q' = keyOf q) →
      dst o q + 16 ≤ dst o' q' ∨ dst o' q' + 16 ≤ dst o q)
    (hsal : ∀ o q, q ∈ cpaPos → src o q % 16 = 0)
    (hsz : ∀ o q, q ∈ cpaPos → szs o q = 16 ∨ szs o q = 0)
    (hR : ∀ o q c, q ∈ cpaPos → szs o q = 16 → c < 8 → R_env o (src o q + 2 * c) .w16)
    {s : SCTAConfig 𝕜 128} {j srcA dstA size m t : Nat} {g : Option Nat}
    (hP : PInv L envV M₀ W_all src dst szs mv s.threads s.sh.toCTALocal)
    (hreads : ∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r)
    (hin : s.sh.inflight[j]? = some (.asyncCopy srcA dstA size m t g)) :
    PInv L envV M₀ W_all src dst szs mv s.threads (afterCopy s.sh j srcA dstA size m).toCTALocal := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hmem : AsyncOp.asyncCopy srcA dstA size m t g ∈ s.sh.inflight := List.mem_of_getElem? hin
  obtain ⟨o, q, hq, hqk, hop, hlat, -⟩ := hG.infl _ hmem
  simp only [opOf, AsyncOp.asyncCopy.injEq] at hop
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hop
  refine ⟨ks, δ, p, ⟨hG.var, hG.pos, hG.le, hG.grp, hG.ple, hG.stand, hG.bars0, hG.barsO, fun op hop => ?_,
    fun hpre o' q' hq' hqk' hlat' hnot' => ?_, fun o' q' hq' hqk' => ?_⟩⟩
  rotate_right
  · have := infl_nil hG (epi_late hG hq' hqk')
    rw [this] at hmem; cases hmem
  · exact hG.infl op (List.mem_of_mem_eraseIdx hop)
  · rw [afterCopy_shared]
    -- the window of chunk `(o', q')` after the copy: the copied chunk's, or as it was
    have hwin : ∀ b, (b + 16 ≤ dst o q ∨ dst o q + 16 ≤ b) →
        WinEq (((s.sh.shared.copy (dst o q) s.sh.global (src o q) (szs o q)).zero (dst o q + szs o q)
          (16 - szs o q))) b s.sh.shared b := by
      intro b hb
      rcases hsz o q hq with h16 | h0
      · rw [h16, Nat.sub_self]
        exact (zero_nil_win' _ hb).trans (copy_win_out s.sh.shared s.sh.global hb)
      · rw [h0, Nat.sub_zero, Nat.add_zero]
        refine (zero_win_out _ (by omega)).trans ?_
        have : s.sh.shared.copy (dst o q) s.sh.global (src o q) 0 = s.sh.shared.clear (dst o q) 0 := by
          simp [Mem.copy]
        rw [this]
        exact clear_win _ (by omega)
    by_cases hsame : o' = o ∧ keyOf q' = keyOf q
    · obtain ⟨rfl, hkey⟩ := hsame
      obtain rfl := latest_eq hq hq' hqk hqk' hlat hlat' hkey
      intro c hc
      rcases hsz o' q' hq with h16 | h0
      · rw [h16, Nat.sub_self, if_pos rfl]
        have hw := (zero_nil_win (s.sh.shared.copy (dst o' q') s.sh.global (src o' q') 16) (dst o' q')).trans
          (copy_win s.sh.shared s.sh.global (dst o' q') (src o' q'))
        rw [load_win (x := 2 * c) (w := .w16) hw (hal o' q' hq') (hsal o' q' hq') (by simp only [Width.bytes]; omega)]
        exact hreads o' _ _ (hR o' q' c hq' h16 hc)
      · rw [h0, Nat.sub_zero, Nat.add_zero, if_neg (by omega)]
        exact load_zero16 _ _ hc
    · have hd := hdisj o q o' q' hq hq' hsame
      have hw := hwin (dst o' q') hd.symm
      have hnot0 : opOf src dst szs δ o' q' (ks o') ∉ s.sh.inflight := by
        intro hin'
        apply hnot'
        refine mem_eraseIdx_of_ne hin' hin ?_
        intro he
        simp only [opOf, AsyncOp.asyncCopy.injEq] at he
        obtain ⟨-, hdd, -, -, ht, -⟩ := he
        have ho : o' = o := Fin.ext ht
        subst ho
        omega
      have hc := hG.cells hpre o' q' hq' hqk' hlat' hnot0
      intro c hcc
      rw [load_win (x := 2 * c) (w := .w16) hw (hal o' q' hq') (hal o' q' hq') (by simp only [Width.bytes]; omega)]
      exact hc c hcc

end C
end Sol.TcK512.GemmCtaE
