import Sol.Tc.GemmLdTabG
import Sol.Tc.GemmCpaG

/-! # What an `ldmatrix` row holds

At an `ldmatrix` place in phase `p`, the 16-byte row a thread names is the chunk of the copy the
table gives, and that chunk holds the eight 16-bit values at the copy's global address: the copy
was issued before the phase's opening barrier, its thread waited for it before that barrier, and no
later copy to the chunk is issued before the phase's closing barrier. -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc
open Checks

variable [GK] [Checks]
variable {a : Nat → Int}

theorem mem_drop_range {a b x : Nat} (h1 : a ≤ x) (h2 : x < b) : x ∈ (List.range b).drop a := by
  rw [List.mem_iff_getElem]
  exact ⟨x - a, by simp; omega, by simp; omega⟩

theorem ld_cond_all {pi t : Nat} (hpi : pi < 16 * nT + 4) (ht : t < 128) :
    ldCond (ldmPosL.getD pi 0) (ldEnt pi t).1 (ldEnt pi t).2 t = true :=
  List.all_eq_true.mp (List.all_eq_true.mp ldOK_ok pi (List.mem_range.mpr hpi)) t (List.mem_range.mpr ht)

/-- The table's conditions, unpacked. -/
theorem ld_cond {pi t : Nat} (hpi : pi < (16 * nT + 4)) (ht : t < 128) :
    let k := ldmPosL.getD pi 0
    let o := (ldEnt pi t).1
    let q := cpaPos.getD (ldEnt pi t).2 0
    o < 128 ∧ q ∈ cpaPos ∧ dstN o q = ldAddr k t ∧ 1 ≤ ph k ∧ ph k ≤ (nT + 2) ∧ q < barsL.getD (ph k - 1) 0 ∧
      cm q < lw (barsL.getD (ph k - 1) 0 + 1) ∧
      ∀ q' ∈ cpaPos, keyOf q' = keyOf q → q < q' → barsL.getD (ph k) 0 < q' := by
  have h := ld_cond_all hpi ht
  simp only [ldCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ho, hi⟩, hd⟩, hp1⟩, hp6⟩, hq⟩, hlw⟩, hlast⟩ := h
  refine ⟨ho, ?_, hd, hp1, hp6, hq, hlw, fun q' hq' hk hlt => ?_⟩
  · have hl : (ldEnt pi t).2 < cpaPos.length := by have := cpa_len; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  · by_contra hc
    have h3 := hlast q' hq'
    rw [hk] at h3
    simp only [beq_self_eq_true, Bool.true_eq_false, false_or, decide_eq_false_iff_not] at h3
    rcases h3 with h3 | h3
    · exact h3 hlt
    · exact h3 (Nat.le_of_not_lt hc)

theorem lw_mono {a b : Nat} (h : a ≤ b) (hb : b ≤ nEnd) : lw a ≤ lw b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge a (n + 1) with h' | h'
    · have h1 := ih (by omega) (by omega)
      have h2 := List.all_eq_true.mp lwMono_ok n (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at h2
      omega
    · have : a = n + 1 := by omega
      subst this; exact le_refl _

theorem ph_low {k : Nat} (hk : k ≤ nEnd) (hp : 1 ≤ ph k) : barsL.getD (ph k - 1) 0 < k := by
  have h := List.all_eq_true.mp phLow_ok k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact h

theorem lw_le_cm {k : Nat} (hk : k < nEnd) : lw k ≤ cm k := (Sol.Tc.GemmThreadG.step_at hk).2.2.2.1

section Read
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite}

/-- Where a thread can stand in phase `p`, `1 ≤ p ≤ (nT + 2)`: past barrier `p - 1`, at most just past
barrier `p`. -/
theorem stand_range {p k : Nat} {st : Status} (hp1 : 1 ≤ p) (hp6 : p ≤ (nT + 2)) (h : Stand p k st) :
    barsL.getD (p - 1) 0 < k ∧ k ≤ barsL.getD p 0 + 1 := by
  rcases h with ⟨hph, hle, -⟩ | ⟨-, hk, -⟩
  · have hle' := hle (by omega)
    have hk3 : k ≤ nEnd := by
      have := Sol.Tc.GemmCtaG.bar_le (p := p) (by omega); omega
    have := ph_low hk3 (by omega)
    rw [hph] at this
    exact ⟨this, by omega⟩
  · have := Sol.Tc.GemmCtaG.bar_next (p := p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega] at this
    exact ⟨by omega, by omega⟩

theorem bar6 {p : Nat} (hp : p ≤ nT + 2) : barsL.getD p 0 ≤ 578 * nT + 700 := (bars_at p (by omega)).2.2.2 hp

/-- At an `ldmatrix` place `k` of phase `p`, the row thread `t` names is the chunk of the table's
copy, and it holds that copy's global values. -/
theorem ld_holds {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all (fun o q => srcN a o.val q) (fun o q => dstN o.val q) ths loc ks δ p)
    {pi t : Nat} (hpi : pi < (16 * nT + 4)) (ht : t < 128) (hpk : ph (ldmPosL.getD pi 0) = p) :
    let o := (ldEnt pi t).1
    let q := cpaPos.getD (ldEnt pi t).2 0
    dstN o q = ldAddr (ldmPosL.getD pi 0) t ∧ ChunkHolds M₀ loc.shared (dstN o q) (srcN a o q) := by
  obtain ⟨ho, hq, hd, hp1, hp6, hqb, hlw, hlast⟩ := ld_cond hpi ht
  intro o q
  rw [hpk] at hp1 hp6 hqb hlw hlast
  refine ⟨hd, ?_⟩
  set oo : Fin 128 := ⟨o, ho⟩ with hoo
  have hst := stand_range hp1 hp6 (hG.stand oo)
  have hall : ∀ i, ks i < epiStart := by
    intro i
    have := stand_range hp1 hp6 (hG.stand i)
    have := bar6 hp6
    simp only [epiStart]; omega
  have hqk : q < ks oo := by omega
  have hlat : Latest q (ks oo) := by
    intro q' hq' h1 h2 hkey
    have := hlast q' hq' hkey h1
    omega
  have hko : ks oo < nEnd := by have := bar6 hp6; omega
  have hlwk : cm q < lw (ks oo) := lt_of_lt_of_le hlw (lw_mono (by omega) (by omega))
  have hnot : opOf (fun o q => srcN a o.val q) (fun o q => dstN o.val q) δ oo q (ks oo) ∉ loc.inflight := by
    intro hin
    obtain ⟨o', q', hq', hq'k, hop, hlat', hwait⟩ := hG.infl _ hin
    simp only [opOf, AsyncOp.asyncCopy.injEq] at hop
    obtain ⟨-, hdd, -, -, hoo', -⟩ := hop
    have ho' : o' = oo := Fin.ext hoo'.symm
    subst ho'
    have hkey : keyOf q' = keyOf q := by
      by_contra hne
      have := dst_disj (t := o) (q := q) (t' := o) (q' := q') ho ho hq hq' (fun h => hne h.2)
      change dstN o q = dstN o q' at hdd
      omega
    have hqq : q' = q := by
      rcases Nat.lt_trichotomy q q' with h | h | h
      · exact absurd hkey (hlat q' hq' h hq'k)
      · exact h.symm
      · exact absurd hkey.symm (hlat' q hq h hqk)
    subst hqq
    have hc := lw_le_cm hko
    have := hwait (by omega)
    omega
  exact hG.cells hall oo q hq hqk hlat hnot
end Read

end Sol.Tc.GemmAddrG
