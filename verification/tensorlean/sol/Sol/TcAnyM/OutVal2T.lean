import Sol.TcAnyM.OutValT
import Sol.TcAnyM.EpiW2T
import Sol.TcAnyM.OutCellOK
import Sol.TcAnyM.GridT

/-! # Each output write's cell and value, for `T` tiles (`out_valT`) -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The C cell of CTA `c` at tile row `r`, column `cc`. -/
abbrev cAddrT (L : Launch 𝕜) (pC : Nat) (c : Fin L.nctaid.size) (r cc : Nat) : Nat :=
  pC + 2 * (64 * L.nctaid.y * (64 * (L.nctaid.x * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).x + r)) +
    (64 * (L.nctaid.pos c.val).y + cc))

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hF in
theorem outPT_eval (c : Fin L.nctaid.size) (r cc : Nat) :
    eval (aOfT L T c) (outPT r cc) = (cAddrT L pC c r cc : ℤ) := by
  have h6 := evalT_a6 hF c
  have hn := evalT_nP hF c
  have hmP := evalT_mP hF c
  have hx : aOfT L T c 0 = (L.nctaid.pos c.val).x := rfl
  have hy : aOfT L T c 1 = (L.nctaid.pos c.val).y := rfl
  have hzz : aOfT L T c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [outPT, cAddrT, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, hn, hmP]
  push_cast
  linear_combination h6 + 8192 * (L.nctaid.y : ℤ) * hx + 128 * hy +
    8192 * (L.nctaid.x : ℤ) * (L.nctaid.y : ℤ) * hzz

include hF hz h9 hok hsok hM hT0 hm hT h4

/-- **An output write** of thread `i` of CTA `c`: its cell is C's tile row `r`, columns `cc` and
`cc + 1`, and it writes the bf16 of the CTA's products there. -/
theorem out_valT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite}
    (hsw : sw ∈ W_allT M T T0 m i) {a : Nat} (hr : sw.RunsAt (envT L M₀ c M T T0 m i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ a = cAddrT L pC c r cc ∧
      sw.val.evalVal (envT L M₀ c M T T0 m i) M₀ =
        some (.pair (.num .bf16 ((CvalTT L M₀ c T r cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalTT L M₀ c T r (cc + 1) : 𝕜) : ExtReal 𝕜))) := by
  have hA := inB_okT hF c
  obtain ⟨k, hk⟩ := hWc_okT M T T0 m i sw hsw
  have hp := out_okT hM hT0 hm hT h4 hk i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  have hcell : ∀ {site : Nat} {A V0 : SymTerm} {q : PackTy} {p1 p2 : CP}, (stwOf T0).lookup site = some (A, V0) →
      readV V0 = some (q, p1, p2) → cpCellOK p1 = true ∧ cpCellOK p2 = true :=
    fun hl hr => cpCell_of hT0 hl hr
  unfold outOK at hp
  split at hp
  · rename_i s1 m1 s2 m2 hvv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, hp⟩ := hp
    split at hp
    · rename_i p hpv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      obtain ⟨⟨⟨⟨hsub, hr64⟩, heven⟩, hc1⟩, hc2⟩ := hp
      generalize hrc : decRCT p = rc at hsub hr64 heven hc1 hc2
      obtain ⟨r, cc⟩ := rc
      have hcc : cc < 64 := by
        have : cc = (decRCT p).2 := by rw [hrc]
        rw [this]; simp only [decRCT]; omega
      rw [evalV_of (conc_okT hF M₀ c M T0 m i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hpv)] at ha
      simp only [Option.some.injEq, Val.int.injEq] at ha
      rw [eval_sub_nil hsub, outPT_eval hF c] at ha
      refine ⟨r, cc, hr64, by omega, heven, by exact_mod_cast ha.symm, ?_⟩
      obtain ⟨ta, tb, hv, hta, htb⟩ := valVarsT_eq hvv
      rw [hv]
      simp only [SymTerm.evalVal, Option.bind_eq_bind]
      rw [half_valT hF hz h9 hok hsok hM hT0 hm hT h4 hcell M₀ c i hta b1 b2 b3 b4 hc1, Option.bind_some,
        half_valT hF hz h9 hok hsok hM hT0 hm hT h4 hcell M₀ c i htb b5 b6 b7 b8 hc2, Option.bind_some, pack_numT]
    · simp at hp
  · cases hp

end Launch

end Sol.TcAnyM.ThreadM
