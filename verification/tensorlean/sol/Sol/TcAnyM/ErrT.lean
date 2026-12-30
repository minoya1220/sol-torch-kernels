import Sol.TcAnyM.ErrChainT
import Sol.TcAnyM.CorrectT
import Sol.TcAnyM.WR.WR9
import Sol.TcAnyM.WR.WR10
import Sol.TcAnyM.WR.WR11

/-! # The GEMM within a float tolerance, for `K = 64 T`, `12 ≤ T ≤ 1000`

`gemm_correctT` gives C exactly in TensorLean's semantics. Here each output write's value is taken as
the hardware computes it (`SymTerm.hwVal`): each `mma` by MMA-Sim's model of the tensor core
(`MmaBf16`), each `add.f32` and the `cvt` to bf16 rounded to nearest. The written bf16 pair is within
`tolTT` of the exact elements of C (`gemm_tolT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge
open Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.TcAnyM.ErrB (u32 e32 u16 e16 rhoM tauM padM MmaBf16 hw_cvt maxF16_ge u32_nonneg e32_nonneg rhoM_le
  tauM_le e32_le)
open Sol.Tc.Gemm (body flat)

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Every output write converts to nearest -/

theorem wr_of {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {j : Nat} (hj : j < nOf T0)
    (hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j)) {c : CSt}
    (hc : recD T0 j = some c) : stvR T0 c = true := by
  rcases hT0 with rfl | rfl | rfl
  · have := hj0.1 rfl
    unfold recD at hc
    rw [show j = 1900 + (j - 1900) by omega, cstepN_add] at hc
    have hk := ck9_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 1900 < 132 := by simp [nOf] at hj; omega
    exact walkR_sound wr9 _ hj' c hc
  · have := hj0.2.1 rfl
    unfold recD at hc
    rw [show j = 2500 + (j - 2500) by omega, cstepN_add] at hc
    have hk := ck10_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 2500 < 110 := by simp [nOf] at hj; omega
    exact walkR_sound wr10 _ hj' c hc
  · have := hj0.2.2 rfl
    unfold recD at hc
    rw [show j = 3100 + (j - 3100) by omega, cstepN_add] at hc
    have hk := ck11_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 3100 < 88 := by simp [nOf] at hj; omega
    exact walkR_sound wr11 _ hj' c hc

theorem rn_okT {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k) : valRn sw.val = true := by
  obtain ⟨s, gi, rest, r, hs, hc, hie, hsw⟩ := writes_memT h
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  rcases iex_wT hie hmem with hw | ⟨t, w, x, vs, hi⟩
  · rw [hw] at hsw; cases hsw
  obtain ⟨j, c, c', hjn, hj0, hc1, hrel, hreg, ⟨f, kk, hfr, hfd⟩, hstep⟩ := stvg_drainT hM hT0 hm hT h4 hs hc hi
  obtain ⟨r0, hr0⟩ := recD_step hT0 hjn hc1 hfr hfd
  have hW' : instrDM (stwOf T0) c.regs gi = true := by
    simp only [stepDM, Bool.and_eq_true, hfr] at hstep
    simpa [hfd] using hstep.2
  have hok := instrDM_gst hW' (by simp [notGSt, hi])
  have hie' : iexC (TLy M (stwExt m (stwOf T0))) c'.regs gi = some r := by rw [← hreg]; exact hie
  have hweq := stv_writes hok hrel.2.2 (iexL_le M _ hr0) hie'
  rw [← hweq] at hsw
  have hq := wr_of hT0 hjn hj0 hc1
  simp only [stvR, hfr, hfd, hi, hr0, List.all_eq_true] at hq
  exact hq sw hsw

theorem addRn_ofT {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {site : Nat} {A V0 : SymTerm}
    (hl : (stwOf T0).lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP} (hr : readV V0 = some (q, p1, p2)) :
    p1.f = .fbin .add {} .f32 ∧ p2.f = .fbin .add {} .f32 := by
  rcases hT0 with rfl | rfl | rfl
  · exact addRn_of addRn9 hl hr
  · exact addRn_of addRn10 hl hr
  · exact addRn_of addRn11 hl hr

theorem rows_ofT {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {site : Nat} {A V0 : SymTerm}
    (hl : (stwOf T0).lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP} (hr : readV V0 = some (q, p1, p2))
    {o : Nat} (ho : o < 128) :
    (RAs (p1.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p1.j).1 < 64 ∧
      RBs (p1.g.headD 0) (o / 32) + 8 * boS (p1.g.headD 0) + (MmaShape.cAt (o % 32) p1.j).2 < 64) ∧
    (RAs (p2.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p2.j).1 < 64 ∧
      RBs (p2.g.headD 0) (o / 32) + 8 * boS (p2.g.headD 0) + (MmaShape.cAt (o % 32) p2.j).2 < 64) := by
  rcases hT0 with rfl | rfl | rfl
  · exact rows_of rows9 hl hr ho
  · exact rows_of rows10 hl hr ho
  · exact rows_of rows11 hl hr ho

/-! ## The hardware valuation of the epilogue -/

section Ops
variable (U : Unspecified 𝕜) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T T0 m : Nat)

/-- The value thread `i` stores at epilogue site `s`, on the hardware. -/
def stwVH (i : Fin 128) (s : Nat) : Option (Val 𝕜) :=
  ((stwExt m (stwOf T0)).lookup s).bind fun x => x.2.hwVal U (envPH U L M₀ c M T i) M₀

/-- The valuation of the output writes on the hardware: each epilogue load element, the hardware's
value of the stored half it reads; everything else the semantics'. -/
def envHT (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p mm =>
    if p = 2 ∧ 2 ≤ mm ∧ mm < 6 ∧ 749 ≤ s ∧ s < 757 then
      (stwVH U L M₀ c M T T0 m ⟨wrTT.getD (32 * i.val + 4 * (s - 749) + (mm - 2)) 0 / 16 % 128, Nat.mod_lt _ (by omega)⟩
        (711 + wrTT.getD (32 * i.val + 4 * (s - 749) + (mm - 2)) 0 % 16)).bind
        (Val.partAt 1 ((ldAT i.val s + 4 * (mm - 2)) % 8 / 4))
    else envT L M₀ c M T T0 m i v
  | _ => envT L M₀ c M T T0 m i v

end Ops

/-- The tolerance of one output half: the bf16 rounding of a value within `EchT` of `C`. -/
def tolTT (amax S C : 𝕜) (T : Nat) : 𝕜 := u16 * (|C| + EchT amax S T) + e16 + EchT amax S T

theorem EchT_le {amax S : 𝕜} {T : Nat} (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ)) (hS0 : 0 ≤ S) (h4 : T ≤ 1000) :
    0 ≤ EchT amax S T ∧ EchT amax S T ≤ 3 * S + 16000 := by
  obtain ⟨hq2, -⟩ := qT_le (𝕜 := 𝕜) h4
  have hq1 : (1 : 𝕜) ≤ (1 + u32) ^ (4 * T) := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 := tauM_le ham0 ham
  have ht0 : (0 : 𝕜) ≤ tauM amax := by
    simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hT : (T : 𝕜) ≤ 1000 := by exact_mod_cast h4
  have hT0 : (0 : 𝕜) ≤ T := by positivity
  simp only [EchT]
  generalize (1 + u32 : 𝕜) ^ (4 * T) = q at *
  generalize (rhoM : 𝕜) = ρ at *
  generalize tauM amax = τ at *
  generalize (e32 : 𝕜) = e at *
  constructor
  · have : 0 ≤ q - 1 := by linarith
    positivity
  · have h1 : q * (ρ * S + 4 * T * τ) ≤ 2 * (S + 4000) := by
      have : ρ * S + 4 * T * τ ≤ S + 4000 := by nlinarith
      have h0 : 0 ≤ ρ * S + 4 * T * τ := by positivity
      calc q * (ρ * S + 4 * T * τ) ≤ 2 * (ρ * S + 4 * T * τ) := mul_le_mul_of_nonneg_right hq2 h0
        _ ≤ _ := by linarith
    have h2 : (q - 1) * S ≤ 1 * S := mul_le_mul_of_nonneg_right (by linarith) hS0
    have h3 : 4 * T * q * e ≤ 8000 := by
      have : q * e ≤ 2 := by nlinarith
      nlinarith
    linarith

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hF hz h9 hok hsok hM hT0 hm hT h4

/-- A stored chain pair on the hardware, at writer `o`. -/
theorem stwVH_eqT (U : Unspecified 𝕜) (htc : MmaBf16 U) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128)
    {site : Nat} {A V0 : SymTerm} (hl : (stwOf T0).lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP}
    (hr : readV V0 = some (q, p1, p2)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax) :
    ∃ x1 x2 : 𝕜, stwVH U L M₀ c M T T0 m o site = some (.pair (.num .fp32 (x1 : ExtReal 𝕜)) (.num .fp32 (x2 : ExtReal 𝕜))) ∧
      |x1 - CvalTT L M₀ c T (RAs (p1.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p1.j).1)
          (RBs (p1.g.headD 0) (o.val / 32) + 8 * boS (p1.g.headD 0) + (MmaShape.cAt (o.val % 32) p1.j).2)| ≤
        EchT amax (SrowT M₀ L c T (RAs (p1.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p1.j).1)
          (RBs (p1.g.headD 0) (o.val / 32) + 8 * boS (p1.g.headD 0) + (MmaShape.cAt (o.val % 32) p1.j).2)) T ∧
      |x2 - CvalTT L M₀ c T (RAs (p2.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p2.j).1)
          (RBs (p2.g.headD 0) (o.val / 32) + 8 * boS (p2.g.headD 0) + (MmaShape.cAt (o.val % 32) p2.j).2)| ≤
        EchT amax (SrowT M₀ L c T (RAs (p2.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p2.j).1)
          (RBs (p2.g.headD 0) (o.val / 32) + 8 * boS (p2.g.headD 0) + (MmaShape.cAt (o.val % 32) p2.j).2)) T := by
  have h9T : 9 ≤ T := by omega
  have hcb := cpCell_of hT0 hl hr
  have hrn := addRn_ofT hT0 hl hr
  obtain ⟨⟨hR1, hC1⟩, ⟨hR2, hC2⟩⟩ := rows_ofT hT0 hl hr o.isLt
  have hx := lookup_stwExt (m := m) hl
  obtain ⟨q', p1', p2', h1, h2, -, hV, V0', hl', hr'⟩ := stwExt_canon hT0 hx
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨-, rfl⟩ := hl'
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, rfl⟩ := hr'
  obtain ⟨x1, hx1, he1⟩ := chain_hwT hF hz h9 hok hsok hM h9T h4 U htc M₀ c o h1 hcb.1 hrn.1 amax ham0 ham
    hR1 hC1 hAel hBel
  obtain ⟨x2, hx2, he2⟩ := chain_hwT hF hz h9 hok hsok hM h9T h4 U htc M₀ c o h2 hcb.2 hrn.2 amax ham0 ham
    hR2 hC2 hAel hBel
  refine ⟨x1, x2, ?_, he1, he2⟩
  simp only [stwVH, hx, Option.bind_some]
  rw [hV, ← hT]
  simp only [packV, SymTerm.hwVal, Option.bind_eq_bind, hx1, hx2, Option.bind_some]
  apply fn2_hwEvalWithInf_of_some
  simp only [Fn2.hwEval]
  exact pack_numT _ _ _ _ _

/-- **One output half on the hardware**: the bf16 of the stored chain its cell check names, within
`tolTT` of `C`. -/
theorem hw_halfT (U : Unspecified 𝕜) (htc : MmaBf16 U) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128)
    (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax)
    {t : SymTerm} {s m' r cc : Nat}
    (hv : ldVarT t = some (s, m')) (hrn : ldRn t = true) (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m') (h5 : m' < 6)
    (hc : cellT T0 i.val s m' r cc = true) (hr64 : r < 64) (hcc : cc < 64) :
    ∃ hb : 𝕜, t.hwVal U (envHT U L M₀ c M T T0 m i) M₀ = some (.num .bf16 (hb : ExtReal 𝕜)) ∧
      |hb - CvalTT L M₀ c T r cc| ≤ tolTT amax (SrowT M₀ L c T r cc) (CvalTT L M₀ c T r cc) T := by
  obtain ⟨md, -, rfl⟩ := ldVarT_eq hv
  obtain ⟨s', m'', he0⟩ := ldRn_eq hrn
  cases he0
  unfold cellT at hc
  rcases hsc : srcCP T0 i.val s m' with _ | ⟨o, p⟩
  · rw [hsc] at hc; cases hc
  rw [hsc] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨-, hR⟩, hC⟩ := hc
  unfold srcCP at hsc
  generalize he : wrTT.getD (32 * i.val + 4 * (s - 749) + (m' - 2)) 0 = e at hsc
  simp only at hsc
  split at hsc
  · rename_i A V0 hl
    split at hsc
    · rename_i q p1 p2 hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hsc
      obtain ⟨rfl, rfl⟩ := hsc
      have hlk : (stwOf T0).lookup (711 + e % 16) = some (A, V0) := hl
      have henv : envHT U L M₀ c M T T0 m i (.warpValue s 2 m') =
          (stwVH U L M₀ c M T T0 m ⟨e / 16 % 128, Nat.mod_lt _ (by omega)⟩ (711 + e % 16)).bind
            (Val.partAt 1 ((ldAT i.val s + 4 * (m' - 2)) % 8 / 4)) := by
        simp only [envHT, show (2 = 2 ∧ 2 ≤ m' ∧ m' < 6 ∧ 749 ≤ s ∧ s < 757) from ⟨rfl, h3, h5, h1, h2⟩, if_true]
        subst he
        rfl
      obtain ⟨x1, x2, hxv, he1, he2⟩ := stwVH_eqT hF hz h9 hok hsok hM hT0 hm hT h4 U htc M₀ c
        ⟨e / 16 % 128, Nat.mod_lt _ (by omega)⟩ hlk hr amax ham0 ham hAel hBel
      rw [hxv, Option.bind_some] at henv
      obtain ⟨xC, hxC, hxe⟩ : ∃ xC : 𝕜, envHT U L M₀ c M T T0 m i (.warpValue s 2 m') =
          some (.num .fp32 (xC : ExtReal 𝕜)) ∧ |xC - CvalTT L M₀ c T r cc| ≤ EchT amax (SrowT M₀ L c T r cc) T := by
        by_cases hh : (ldAT i.val s + 4 * (m' - 2)) % 8 / 4 = 0
        · simp only [hh, if_true] at hR hC
          refine ⟨x1, ?_, ?_⟩
          · rw [henv, hh]
            simp only [Val.partAt, show (0 : Nat) < 2 ^ 0 by norm_num, if_true]
          · rw [← hR, ← hC]; exact he1
        · have hh1 : (ldAT i.val s + 4 * (m' - 2)) % 8 / 4 = 1 := by omega
          simp only [hh, if_false] at hR hC
          refine ⟨x2, ?_, ?_⟩
          · rw [henv, hh1]
            simp only [Val.partAt, show ¬ ((1 : Nat) < 2 ^ 0) by norm_num, if_false, show 1 - 2 ^ 0 = 0 by norm_num,
              if_true]
          · rw [← hR, ← hC]; exact he2
      obtain ⟨hS0, hS1⟩ := SrowT_le M₀ c ham0 ham h4 hr64 hcc hAel hBel
      obtain ⟨hE0, hE1⟩ := EchT_le (S := SrowT M₀ L c T r cc) ham0 ham hS0 h4
      have hCle : |CvalTT L M₀ c T r cc| ≤ SrowT M₀ L c T r cc := by
        simp only [CvalTT, SrowT]
        exact abs_sum_map_le _ _
      have hxle : |xC| ≤ |CvalTT L M₀ c T r cc| + EchT amax (SrowT M₀ L c T r cc) T := by
        have := abs_sub_abs_le_abs_sub xC (CvalTT L M₀ c T r cc); linarith
      have hm16 := maxF16_ge (𝕜 := 𝕜)
      have hmarg : |xC| ≤ FloatFormat.bf16.maxFinite := by
        have h96 : 4 * (2 : 𝕜) ^ (96 : ℕ) + 16000 ≤ 2 ^ (127 : ℕ) := by norm_num
        linarith
      obtain ⟨hb, hhb⟩ := hwFit_some_of_abs_le (𝕜 := 𝕜) .bf16 false (z := xC) hmarg
      have hhb' : hwFit .bf16 {} ((xC : 𝕜) : ExtReal 𝕜) = some (hb : ExtReal 𝕜) := hhb
      have hberr := abs_hwFit_sub_le (𝕜 := 𝕜) .bf16 {} hhb' hmarg
      refine ⟨hb, ?_, ?_⟩
      · simp only [SymTerm.hwVal, hxC, Option.bind_eq_bind, Option.bind_some]
        exact hw_cvt U M₀ (by simp [FP.ofVal]) hhb'
      · have hb1 : |hb - xC| ≤ u16 * |xC| + e16 := hberr
        have hu16 : (0 : 𝕜) ≤ u16 := by simp only [u16, roundUnit]; positivity
        have hux : u16 * |xC| ≤ u16 * (|CvalTT L M₀ c T r cc| + EchT amax (SrowT M₀ L c T r cc) T) :=
          mul_le_mul_of_nonneg_left hxle hu16
        have htri : |hb - CvalTT L M₀ c T r cc| ≤ |hb - xC| + |xC - CvalTT L M₀ c T r cc| := abs_sub_le _ _ _
        simp only [tolTT]
        linarith
    · cases hsc
  · cases hsc

/-- **An output write on the hardware**, thread `i` of CTA `c`: its cell is C's tile row `r`, columns
`cc`, `cc + 1`, and the bf16 pair it writes is within `tolTT` of the CTA's exact products. -/
theorem hw_writeT (U : Unspecified 𝕜) (htc : MmaBf16 U) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128)
    (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax)
    {sw : SymGlobalWrite} (hsw : sw ∈ W_allT M T T0 m i) {a : Nat} (hr : sw.RunsAt (envT L M₀ c M T T0 m i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ a = cAddrT L pC c r cc ∧
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envHT U L M₀ c M T T0 m i) M₀ =
          some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalTT L M₀ c T r cc| ≤ tolTT amax (SrowT M₀ L c T r cc) (CvalTT L M₀ c T r cc) T ∧
        |h1 - CvalTT L M₀ c T r (cc + 1)| ≤ tolTT amax (SrowT M₀ L c T r (cc + 1)) (CvalTT L M₀ c T r (cc + 1)) T := by
  have hA := inB_okT hF c
  obtain ⟨k, hk⟩ := hWc_okT M T T0 m i sw hsw
  have hp := out_okT hM hT0 hm hT h4 hk i.val i.isLt
  have hrn := rn_okT hM hT0 hm hT h4 hk
  obtain ⟨-, ha, -⟩ := hr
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
      obtain ⟨ta', tb', hv', hra, hrb⟩ := valRn_eq hrn
      rw [hv] at hv'
      simp only [SymTerm.app2.injEq, true_and] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain ⟨x0, hx0, he0⟩ := hw_halfT hF hz h9 hok hsok hM hT0 hm hT h4 U htc M₀ c i amax ham0 ham hAel hBel
        hta hra b1 b2 b3 b4 hc1 hr64 hcc
      obtain ⟨x1, hx1, he1⟩ := hw_halfT hF hz h9 hok hsok hM hT0 hm hT h4 U htc M₀ c i amax ham0 ham hAel hBel
        htb hrb b5 b6 b7 b8 hc2 hr64 (by omega)
      refine ⟨x0, x1, ?_, he0, he1⟩
      rw [hv]
      simp only [SymTerm.hwVal, hx0, hx1, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval]
      exact pack_numT _ _ _ _ _
    · simp at hp
  · cases hp

end Launch

/-! ## The whole launch -/

/-- The magnitudes of all products of C's element at global row `R`, column `Cc`. -/
def SGT (M₀ : Mem 𝕜) (pA pB T R Cc : Nat) : 𝕜 :=
  ((List.range (64 * T)).map fun k => |bfT M₀ (pA + 2 * (64 * T * R + k)) * bfT M₀ (pB + 2 * (64 * T * Cc + k))|).sum

section Grid
variable {L : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
include hF

theorem AvT_A (c : Fin L.nctaid.size) (r k : Nat) :
    AvT M₀ (eval (aOfT L T c) baseAT) T r k =
      bfT M₀ (pA + 2 * (64 * T * (64 * ((L.nctaid.pos c.val).x + L.nctaid.x * (L.nctaid.pos c.val).z) + r) + k)) := by
  unfold AvT
  apply congrArg
  rw [baseAT_eval hF]
  apply toNat_eqT
  push_cast
  ring

theorem AvT_B (c : Fin L.nctaid.size) (r k : Nat) :
    AvT M₀ (eval (aOfT L T c) baseBT) T r k =
      bfT M₀ (pB + 2 * (64 * T * (64 * ((L.nctaid.pos c.val).y + L.nctaid.y * (L.nctaid.pos c.val).z) + r) + k)) := by
  unfold AvT
  apply congrArg
  rw [baseBT_eval hF]
  apply toNat_eqT
  push_cast
  ring

theorem SrowT_eq (c : Fin L.nctaid.size) (r cc : Nat) :
    SrowT M₀ L c T r cc = SGT M₀ pA pB T (64 * (L.nctaid.x * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).x + r))
      (64 * (L.nctaid.y * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).y + cc)) := by
  simp only [SrowT, SGT, AvT_A hF, AvT_B hF]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  congr 5 <;> ring

end Grid

/-- **The GEMM within a float tolerance, for any `K = 64 T`, `12 ≤ T ≤ 1000`.** For every batched
launch of full 64×64 tiles within the batch limits (`CovT`), every output write of every thread of
every CTA, taken as the hardware computes it, is within `tolTT` of the exact elements of C. Each `mma`
follows `MmaBf16` (MMA-Sim's tensor-core accumulation or the sm_120 variant; an assumption about the
GPU beyond the PTX ISA); each `add.f32` and the `cvt` to bf16 round to nearest. The write at C's cell
(row `R`, columns `Cc`, `Cc + 1` of the stacked batches) holds bf16 values `h0`, `h1` with
`|h0 - CvalGT R Cc| ≤ tolTT amax (SGT R Cc) (CvalGT R Cc) T`, where `SGT R Cc = Σ_k |A[R][k] · B[Cc][k]|`
and `tolTT ≈ 2^-8 |C| + (1.3·10^-6 + 4.8·10^-7 T) · SGT` (`2^-8` the bf16 output's half ulp; the `T`
term is the chain of `4 T` f32 additions). Hypotheses: every element of A and B at most
`amax ≤ 2^40` in magnitude. -/
theorem gemm_tolT {L : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
    (h12 : 12 ≤ T) (h4 : T ≤ 1000) (hcov : CovT L.nctaid.z T)
    (U : Unspecified 𝕜) (htc : MmaBf16 U) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAg : ∀ R k, R < 64 * (L.nctaid.x * L.nctaid.z) → k < 64 * T → |bfT M₀ (pA + 2 * (64 * T * R + k))| ≤ amax)
    (hBg : ∀ R k, R < 64 * (L.nctaid.y * L.nctaid.z) → k < 64 * T → |bfT M₀ (pB + 2 * (64 * T * R + k))| ≤ amax)
    (c : Fin L.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_allT MT T (T0of T) (mOf T) i)
    {a : Nat} (hr : sw.RunsAt (envT L M₀ c MT T (T0of T) (mOf T) i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ a = cAddrT L pC c r cc ∧
      let R := 64 * (L.nctaid.x * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).x + r)
      let Cc := 64 * (L.nctaid.y * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).y + cc)
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envHT U L M₀ c MT T (T0of T) (mOf T) i) M₀ =
          some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalGT M₀ pA pB T R Cc| ≤ tolTT amax (SGT M₀ pA pB T R Cc) (CvalGT M₀ pA pB T R Cc) T ∧
        |h1 - CvalGT M₀ pA pB T R (Cc + 1)| ≤ tolTT amax (SGT M₀ pA pB T R (Cc + 1)) (CvalGT M₀ pA pB T R (Cc + 1)) T := by
  obtain ⟨Z, B9, hok, hsok, hz, h9⟩ := box_ofS hcov
  have hT0 := T0_cases T
  obtain ⟨hT, hm⟩ := T_split h12
  have hM := MT_room
  obtain ⟨hx, hy, hzc⟩ := dim3_pos_lt c.isLt
  have hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax := by
    intro r k hr hk
    rw [AvT_A hF]
    apply hAg _ _ _ hk
    have : (L.nctaid.pos c.val).x + L.nctaid.x * (L.nctaid.pos c.val).z + 1 ≤ L.nctaid.x * L.nctaid.z := by nlinarith
    omega
  have hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax := by
    intro r k hr hk
    rw [AvT_B hF]
    apply hBg _ _ _ hk
    have : (L.nctaid.pos c.val).y + L.nctaid.y * (L.nctaid.pos c.val).z + 1 ≤ L.nctaid.y * L.nctaid.z := by nlinarith
    omega
  obtain ⟨r, cc, hr64, hcc, he, ha, h0, h1, hv, e0, e1⟩ :=
    hw_writeT hF hz h9 hok hsok hM hT0 hm hT h4 U htc M₀ c i amax ham0 ham hAel hBel hsw hr
  refine ⟨r, cc, hr64, hcc, he, ha, h0, h1, hv, ?_, ?_⟩
  · rw [CvalTT_eq hF, SrowT_eq hF] at e0; exact e0
  · rw [CvalTT_eq hF, SrowT_eq hF] at e1
    rw [show 64 * (L.nctaid.y * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).y + cc) + 1 =
      64 * (L.nctaid.y * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).y + (cc + 1)) by ring]
    exact e1

end Sol.TcAnyM.ThreadM
