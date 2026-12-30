import Sol.TcAnyM.CoverT
import Sol.TcAnyM.SrcBoxT

/-! # The GEMM kernel computes `C_b = A_b·B_bᵀ` for any `K = 64 T`, `12 ≤ T ≤ 1000`

`gemm_correctT`: for every batched launch within the batch limits (`CovT`), once every thread has
finished, every C cell pair holds the bf16 values of the exact row-times-row sums over all `K`
columns. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- C's element at global row `R`, column `Cc`: row `R` of A against row `Cc` of B over the `64 T`
columns, exactly. A is row-major `M × 64 T` at `pA`, B row-major `N × 64 T` at `pB`. -/
def CvalGT (M₀ : Mem 𝕜) (pA pB T R Cc : Nat) : 𝕜 :=
  ((List.range (64 * T)).map fun k => bfT M₀ (pA + 2 * (64 * T * R + k)) * bfT M₀ (pB + 2 * (64 * T * Cc + k))).sum

theorem toNat_eqT {z : ℤ} {n : ℕ} (h : z = n) : z.toNat = n := by rw [h]; exact Int.toNat_natCast n

section Grid
variable {L : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
include hF

theorem baseAT_eval (c : Fin L.nctaid.size) :
    eval (aOfT L T c) baseAT = (pA : Int) + 8192 * T * ((L.nctaid.pos c.val).x + L.nctaid.x * (L.nctaid.pos c.val).z) := by
  have h4 := evalT_a4 hF c
  have hmP := evalT_mP hF c
  have hT3 := hF.T3
  have h93 : aOfT L T c 9 = (T : Int) - 3 := rfl
  have hx : aOfT L T c 0 = (L.nctaid.pos c.val).x := rfl
  have hzz : aOfT L T c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [baseAT, PT, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, hmP, h93, hx, hzz]
  push_cast
  linear_combination h4

theorem baseBT_eval (c : Fin L.nctaid.size) :
    eval (aOfT L T c) baseBT = (pB : Int) + 8192 * T * ((L.nctaid.pos c.val).y + L.nctaid.y * (L.nctaid.pos c.val).z) := by
  have h5 := evalT_a5 hF c
  have hnP := evalT_nP hF c
  have h93 : aOfT L T c 9 = (T : Int) - 3 := rfl
  have hy : aOfT L T c 1 = (L.nctaid.pos c.val).y := rfl
  have hzz : aOfT L T c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [baseBT, PT, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, hnP, h93, hy, hzz]
  push_cast
  linear_combination h5

/-- The CTA's product is C's element at its tile's row and column, in its batch. -/
theorem CvalTT_eq (c : Fin L.nctaid.size) (r cc : Nat) :
    CvalTT L M₀ c T r cc = CvalGT M₀ pA pB T (64 * (L.nctaid.x * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).x + r))
      (64 * (L.nctaid.y * (L.nctaid.pos c.val).z) + (64 * (L.nctaid.pos c.val).y + cc)) := by
  simp only [CvalTT, CvalGT, AvT, baseAT_eval hF, baseBT_eval hF]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  congr 2
  · apply toNat_eqT; push_cast; ring
  · apply toNat_eqT; push_cast; ring

end Grid

theorem split_eqT {N A B R C : Nat} (hB : B < N) (hC : C < N) (h : N * A + B = N * R + C) : A = R ∧ B = C := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· / N) h
  have h2 := congrArg (· % N) h
  simp only [Nat.mul_add_div hN, Nat.div_eq_of_lt hB, Nat.div_eq_of_lt hC, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hC, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The run's table size. -/
def MT : Nat := 16 + 3 * Mmax

theorem MT_room : Mroom MT := le_refl _

/-- `T` as `T0 + 3 m`. -/
def T0of (T : Nat) : Nat := 9 + T % 3
def mOf (T : Nat) : Nat := (T - T0of T) / 3

theorem T0_cases (T : Nat) : T0of T = 9 ∨ T0of T = 10 ∨ T0of T = 11 := by unfold T0of; omega
theorem T_split {T : Nat} (h : 12 ≤ T) : T = T0of T + 3 * mOf T ∧ 1 ≤ mOf T := by unfold mOf T0of; omega

/-- **The GEMM kernel computes `C_b = A_b·B_bᵀ` for every batched launch of full 64×64 tiles with
`K = 64 T`, `12 ≤ T ≤ 1000`, within the batch limits** (`CovT`: up to 2 batches with `T ≤ 1003`, down
to 128 batches with `T ≤ 16`; set by the wrapper's 32-bit A and B batch offsets). A is row-major
`64m × K` per batch at `pA`, B row-major `64n × K` per batch at `pB`, C row-major `64m × 64n` per
batch at `pC`, the batches stored one after another. Once every thread of every CTA has finished,
batch `b`'s C cell at row `R`, columns `Cc` and `Cc + 1` (even `Cc`) holds the pair of bf16 values:
row `R` of batch `b` of A against rows `Cc` and `Cc + 1` of batch `b` of B, summed over all `K`
columns in the exact arithmetic of TensorLean's semantics (`CvalGT` on the stacked rows).
Hypotheses on global memory at launch: 16-bit loads fit 16 bits, A and B hold finite bf16 values,
cells are disjoint and at most 8 bytes, A and B lie outside C, and no cell straddles C's bounds. -/
theorem gemm_correctT {L : Launch 𝕜} {M₀ : Mem 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
    (h12 : 12 ≤ T) (h4 : T ≤ 1000) (hcov : CovT L.nctaid.z T)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < 64 * (L.nctaid.x * L.nctaid.z) → k < 64 * T →
      ∃ v : 𝕜, M₀.load (pA + 2 * (64 * T * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < 64 * (L.nctaid.y * L.nctaid.z) → k < 64 * T →
      ∃ v : 𝕜, M₀.load (pB + 2 * (64 * T * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 8192 * L.nctaid.x * L.nctaid.z * T ≤ pC ∨ CendT L pC ≤ pA)
    (hregB : (pB : ℤ) + 8192 * L.nctaid.y * L.nctaid.z * T ≤ pC ∨ CendT L pC ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ CendT L pC ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ CendT L pC))
    (regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.Tc.Gemm.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < L.nctaid.z → R < 64 * L.nctaid.x → Cc < 64 * L.nctaid.y → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (64 * L.nctaid.y * (64 * (L.nctaid.x * b) + R) + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalGT M₀ pA pB T (64 * (L.nctaid.x * b) + R) (64 * (L.nctaid.y * b) + Cc) : 𝕜) :
            ExtReal 𝕜))
          (.num .bf16 ((CvalGT M₀ pA pB T (64 * (L.nctaid.x * b) + R) (64 * (L.nctaid.y * b) + (Cc + 1)) : 𝕜) :
            ExtReal 𝕜))⟩ := by
  obtain ⟨Z, B9, hok, hsok, hz, h9⟩ := box_ofS hcov
  have hT0 := T0_cases T
  obtain ⟨hT, hm⟩ := T_split h12
  have hM := MT_room
  have h9T : 9 ≤ T := by omega
  -- The copies' sources hold finite bf16 values.
  have hMb : ∀ (c : Fin L.nctaid.size) (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV L M₀ c MT T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)) := by
    intro c o cp cc hcp hcc
    have hs := srcV_exact hF hz h9 hok hsok hM h9T h4 M₀ c o hcp
    obtain ⟨hx, hy, hzc⟩ := dim3_pos_lt c.isLt
    have hcp8 : cp / 8 < T := by unfold n_cp at hcp; omega
    by_cases hAB : cp % 8 < 4
    · rw [if_pos hAB, baseAT_eval hF c] at hs
      obtain ⟨v, hv⟩ := hA (64 * ((L.nctaid.pos c.val).x + L.nctaid.x * (L.nctaid.pos c.val).z) + (16 * (cp % 4) + o.val / 8))
        (64 * (cp / 8) + 8 * (o.val % 8) + cc) (by
          have : (L.nctaid.pos c.val).x + L.nctaid.x * (L.nctaid.pos c.val).z + 1 ≤ L.nctaid.x * L.nctaid.z := by
            nlinarith
          have := o.isLt
          omega) (by have h1 : @LT.lt Nat _ cc 8 := hcc; have h3 := o.isLt; omega)
      refine ⟨v, ?_⟩
      rw [← hv]
      apply congrArg (fun z => M₀.load z .w16)
      zify
      rw [hs]; push_cast; ring
    · rw [if_neg hAB, baseBT_eval hF c] at hs
      obtain ⟨v, hv⟩ := hB (64 * ((L.nctaid.pos c.val).y + L.nctaid.y * (L.nctaid.pos c.val).z) + (16 * (cp % 4) + o.val / 8))
        (64 * (cp / 8) + 8 * (o.val % 8) + cc) (by
          have : (L.nctaid.pos c.val).y + L.nctaid.y * (L.nctaid.pos c.val).z + 1 ≤ L.nctaid.y * L.nctaid.z := by
            nlinarith
          have := o.isLt
          omega) (by have h1 : @LT.lt Nat _ cc 8 := hcc; have h3 := o.isLt; omega)
      refine ⟨v, ?_⟩
      rw [← hv]
      apply congrArg (fun z => M₀.load z .w16)
      zify
      rw [hs]; push_cast; ring
  intro b R Cc hb hR hCc he
  have hnx : 0 < L.nctaid.x := by have := hF.m1; omega
  have hny : 0 < L.nctaid.y := by have := hF.n1; omega
  let cid : Dim3 := ⟨R / 64, Cc / 64, b⟩
  have hcx : cid.x < L.nctaid.x := by simp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by simp only [cid]; omega
  have hcz : cid.z < L.nctaid.z := hb
  let c0 : Fin L.nctaid.size := ⟨dim3Flat L.nctaid cid, dim3Flat_lt hcx hcy hcz⟩
  have hpos : L.nctaid.pos c0.val = cid := dim3_pos_flat hcx hcy hcz
  obtain ⟨i, sw, hsw, hrun0⟩ := coverT hF hM hT0 hm hT h4 M₀ c0 (R % 64) (Cc % 64) (by omega) (by omega) (by omega)
  have haddr : cAddrT L pC c0 (R % 64) (Cc % 64) = pC + 2 * (64 * L.nctaid.y * (64 * (L.nctaid.x * b) + R) + Cc) := by
    simp only [cAddrT, hpos, cid]
    rw [show 64 * (R / 64) + R % 64 = R by omega, show 64 * (Cc / 64) + Cc % 64 = Cc by omega]
  rw [haddr] at hrun0
  obtain ⟨-, hw, -⟩ := gemm_gridT hF hz h9 hok hM hT0 hm hT h4 hM16 hMb hdisj hle8 hregA hregB hcut regs hrun hfin
  obtain ⟨c', i', sw', v, hsw', hwd, hrun', hrd, hag⟩ := hw c0 i sw _ hsw hrun0
  obtain ⟨hw32, -, -, -⟩ := runs_atT hF hM hT0 hm hT h4 hsw hrun0
  obtain ⟨r', cc', hr', hcc', he', ha', hval⟩ := out_valT hF hz h9 hok hsok hM hT0 hm hT h4 M₀ c' i' hsw' hrun'
  obtain ⟨hx', hy', hz'⟩ := dim3_pos_lt c'.isLt
  simp only [cAddrT] at ha'
  obtain ⟨h1, h2⟩ := split_eqT (N := 64 * L.nctaid.y) (by omega) (by omega)
    (show 64 * L.nctaid.y * (64 * (L.nctaid.x * (L.nctaid.pos c'.val).z) + (64 * (L.nctaid.pos c'.val).x + r')) +
      (64 * (L.nctaid.pos c'.val).y + cc') = 64 * L.nctaid.y * (64 * (L.nctaid.x * b) + R) + Cc by omega)
  rw [show 64 * (L.nctaid.x * (L.nctaid.pos c'.val).z) + (64 * (L.nctaid.pos c'.val).x + r') =
      64 * L.nctaid.x * (L.nctaid.pos c'.val).z + (64 * (L.nctaid.pos c'.val).x + r') by ring,
    show 64 * (L.nctaid.x * b) + R = 64 * L.nctaid.x * b + R by ring] at h1
  obtain ⟨h3, h4'⟩ := split_eqT (N := 64 * L.nctaid.x) (by omega) (by omega) h1
  rw [CvalTT_eq hF, CvalTT_eq hF, h3, h4', show 64 * (L.nctaid.pos c'.val).y + (cc' + 1) = Cc + 1 by omega, h2] at hval
  rw [hw32] at hrd hag
  rw [hrd, (hag _ hval).eq_of_pair]

end Sol.TcAnyM.ThreadM
