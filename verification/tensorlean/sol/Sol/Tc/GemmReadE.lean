import Sol.Tc.GemmThreadE
import Sol.Tc.GemmBridgeE
import Sol.Tc.GemmCpaE
import Sol.Tc.GemmReadG

/-! # What an `ldmatrix` row holds (edge launch)

At an `ldmatrix` place in phase `p`, the 16-byte row a thread names is the chunk of the copy the
full-tile table gives (the places, row addresses and copy destinations are the same here), and that
chunk holds what that copy left: the eight 16-bit values at its global address where its row is
inside the matrix, zeros where it is past it. -/

namespace Sol.Tc.GemmAddrE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE Sol.Tc.SymTc
open Sol.Tc.GemmInvG (cpaPos keyOf barsL ph cm lw epiStart Latest)
open Sol.Tc.GemmAddrG (ldEnt ldAddr ld_cond lw_mono ph_low lw_le_cm bar6)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE
open scoped Sol.Tc.GemmRunG

variable [GK] [Checks] [GKE] [ChecksE]
variable {a : Nat → Int}

theorem cpaPos_lt : ∀ {q : Nat}, q ∈ cpaPos → q < kE := by
  intro q hq; exact (Sol.Tc.GemmThreadE.cpa_lt hq).2

/-- The table's conditions, with the edge launch's copy destinations. -/
theorem ld_condE {pi t : Nat} (hpi : pi < (16 * nT + 4)) (ht : t < 128) :
    let k := ldmPosL.getD pi 0
    let o := (ldEnt pi t).1
    let q := cpaPos.getD (ldEnt pi t).2 0
    o < 128 ∧ q ∈ cpaPos ∧ dstN o q = ldAddr k t ∧ 1 ≤ ph k ∧ ph k ≤ (nT + 2) ∧ q < barsL.getD (ph k - 1) 0 ∧
      cm q < lw (barsL.getD (ph k - 1) 0 + 1) ∧
      ∀ q' ∈ cpaPos, keyOf q' = keyOf q → q < q' → barsL.getD (ph k) 0 < q' := by
  obtain ⟨ho, hq, hd, hrest⟩ := ld_cond hpi ht
  exact ⟨ho, hq, by rw [Sol.Tc.GemmBridgeE.dstN_eq _ (cpaPos_lt hq)]; exact hd, hrest⟩

section Read
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {mv : Fin 128 → Nat}

/-- Where a thread can stand in phase `p`, `1 ≤ p ≤ (nT + 2)`: past barrier `p - 1`, at most just past
barrier `p`. -/
theorem stand_range {p k : Nat} {st : Status} (hp1 : 1 ≤ p) (hp6 : p ≤ (nT + 2)) (h : Stand p k st) :
    barsL.getD (p - 1) 0 < k ∧ k ≤ barsL.getD p 0 + 1 := by
  rcases h with ⟨hph, hle, -⟩ | ⟨-, hk, -⟩
  · have hle' := hle (by omega)
    have hk3 : k ≤ nEnd := by
      have := Sol.Tc.GemmCtaE.bar_le (p := p) (by omega); omega
    have := ph_low hk3 (by omega)
    rw [hph] at this
    exact ⟨this, by omega⟩
  · have := Sol.Tc.GemmCtaE.bar_next (p := p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega] at this
    exact ⟨by omega, by omega⟩

/-- At an `ldmatrix` place `k` of phase `p`, the row thread `t` names is the chunk of the table's
copy, and it holds what that copy left. -/
theorem ld_holds {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all (fun o q => srcN a o.val q) (fun o q => dstN o.val q)
      (fun o q => szN a o.val q) mv ths loc ks δ p)
    {pi t : Nat} (hpi : pi < (16 * nT + 4)) (ht : t < 128) (hpk : ph (ldmPosL.getD pi 0) = p) :
    let o := (ldEnt pi t).1
    let q := cpaPos.getD (ldEnt pi t).2 0
    dstN o q = ldAddr (ldmPosL.getD pi 0) t ∧
      ChunkHolds M₀ loc.shared (dstN o q) (srcN a o q) (szN a o q) := by
  obtain ⟨ho, hq, hd, hp1, hp6, hqb, hlw, hlast⟩ := ld_condE hpi ht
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
  have hnot : opOf (fun o q => srcN a o.val q) (fun o q => dstN o.val q) (fun o q => szN a o.val q) δ oo q (ks oo)
      ∉ loc.inflight := by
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

end Sol.Tc.GemmAddrE
