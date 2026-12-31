import Sol.Tc.GemmOutE

/-! # The full-tile GEMM, from the edge-tile one

A launch of full tiles is a launch with `M = 64 m` and `N = 64 n` (`launchE_of`), so its exactness
(`gemm_correct_all`) is `Sol.Tc.GemmOutE.gemm_correctE_all` at those sizes. -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmGridG
open PtxSem.Symbolic.GridSoundVal Sol.Tc.GemmLaunchG

variable [GK] [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

omit [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE] in
theorem pvalL_full (m n : Nat) : Sol.Tc.GemmLaunchE.pvalL (64 * m) (64 * n) pA pB pC = pvalL m n pA pB pC := by
  funext off w
  unfold Sol.Tc.GemmLaunchE.pvalL pvalL
  split <;> simp <;> ring

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE] in
/-- A launch of full tiles as a launch of `64 m × 64 n` matrices. -/
theorem launchE_of (hF : LaunchG Lg pA pB pC) :
    Sol.Tc.GemmLaunchE.LaunchE Lg (64 * Lg.nctaid.x) (64 * Lg.nctaid.y) pA pB pC := by
  have := hF.m1; have := hF.n1
  exact { hF with
    Mlo := by omega
    Mhi := le_rfl
    Nlo := by omega
    Nhi := le_rfl
    N8 := by omega
    param := fun off w z h => hF.param off w z (pvalL_full _ _ ▸ h) }

/-- **The GEMM kernel computes `C_b = A_b·B_bᵀ` for every batched launch of full 64×64 tiles.** Take
any grid of `m × n × l` CTAs (`1 ≤ m, n, l ≤ 128`), `K = (64 * nT)`, `l` batches stored one after another:
A row-major `64m × (64 * nT)` per batch at `pA`, B row-major `64n × (64 * nT)` per batch at `pB`, C row-major
`64m × 64n` per batch at `pC`, the bases 16-byte aligned (`LaunchG`). Once every thread of every CTA
has finished, batch `b`'s C cell at row `R`, columns `Cc` and `Cc + 1` (even `Cc`) holds the pair of
bf16 values: row `R` of batch `b` of A against rows `Cc` and `Cc + 1` of batch `b` of B, summed over
the (64 * nT) columns in the exact arithmetic of TensorLean's semantics (`CvalG` on the stacked rows). Hypotheses on
global memory at launch: 16-bit loads fit 16 bits, A and B hold finite bf16 values, cells are
disjoint and at most 8 bytes, A and B lie outside C, and no cell straddles C's bounds. -/
theorem gemm_correct_all (hF : LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pA + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pB + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + (8192 * nT) * Lg.nctaid.x * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + (8192 * nT) * Lg.nctaid.y * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init Sol.Tc.Gemm.body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < Lg.nctaid.z → R < 64 * Lg.nctaid.x → Cc < 64 * Lg.nctaid.y → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * b) + R) + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + Cc) : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + (Cc + 1)) : 𝕜) : ExtReal 𝕜))⟩ := by
  intro b R Cc hb hR hCc he
  have hE : Sol.Tc.GemmGridE.Cend (Lg := Lg) (M := 64 * Lg.nctaid.x) (N := 64 * Lg.nctaid.y) (pC := pC) =
      Cend (Lg := Lg) (pC := pC) := by simp only [Sol.Tc.GemmGridE.Cend, Cend]; push_cast; ring
  have h := Sol.Tc.GemmOutE.gemm_correctE_all (launchE_of hF) hM16
    (fun R k h => hA R k (by rwa [← Nat.mul_assoc])) (fun R k h => hB R k (by rwa [← Nat.mul_assoc])) hdisj hle8
    (by rw [hE]; push_cast; convert hregA using 2; ring) (by rw [hE]; push_cast; convert hregB using 2; ring)
    (by rw [hE]; exact hcut) regs hrun hfin b R Cc hb hR hCc he
  have hv (C : Nat) : Sol.Tc.GemmOutE.CvalE M₀ (64 * Lg.nctaid.x) (64 * Lg.nctaid.y) pA pB b R C =
      CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + C) := by
    simp only [← Nat.mul_assoc]; rfl
  rw [hv, hv] at h
  convert h using 3; ring

end Sol.Tc.GemmOutG
