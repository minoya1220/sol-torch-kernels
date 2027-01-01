import Sol.Tc.GemmOutE

/-! # The full-tile GEMM, from the edge-tile one

A launch of full tiles is a launch with `M = 64 m` and `N = 64 n` (`launchE_of`), so its exactness
(`gemm_correct_all`) is `Sol.Tc.GemmOutE.gemm_correctE_all` at those sizes. The full-tile trace has its own recorded
writes `W_all`, which `gemm_tol` speaks of: a run leaves in each one's cell the value it records, and leaves every other
cell alone (`Sol.Tc.GemmGridG.gemm_grid`), because the edge-tile trace's writes go to the same cells. -/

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

omit [GK] [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] in
theorem Cend_full (Lg : Launch 𝕜) (pC : Nat) :
    Sol.Tc.GemmGridE.Cend (Lg := Lg) (M := 64 * Lg.nctaid.x) (N := 64 * Lg.nctaid.y) (pC := pC) =
      Cend (Lg := Lg) (pC := pC) := by
  simp only [Sol.Tc.GemmGridE.Cend, Cend]; push_cast; ring

omit [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE] [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem CvalE_full (M₀ : Mem 𝕜) (m n pA pB b R C : Nat) :
    Sol.Tc.GemmOutE.CvalE M₀ (64 * m) (64 * n) pA pB b R C = CvalG M₀ pA pB (64 * (m * b) + R) (64 * (n * b) + C) := by
  simp only [← Nat.mul_assoc]; rfl

/-- The two traces' copies read the same cells. -/
theorem srcN_full (hF : LaunchG Lg pA pB pC) (c : Fin Lg.nctaid.size) {o q : Nat} (ho : o < 128)
    (hq : q ∈ Sol.Tc.GemmInvG.cpaPos) :
    Sol.Tc.GemmAddrE.srcN (Sol.Tc.GemmEnvE.aOf Lg c) o q = Sol.Tc.GemmAddrG.srcN (Sol.Tc.GemmEnvG.aOf Lg c) o q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have hi' : i < 8 * nT := by have := Checks.cpa_len; omega
  have e : Sol.Tc.GemmInvG.cpaPos[i] = Sol.Tc.GemmInvG.cpaPos.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
  have hA : Sol.Tc.GemmFragE.aBase (Sol.Tc.GemmEnvE.aOf Lg c) = Sol.Tc.GemmFragG.aBase (Sol.Tc.GemmEnvG.aOf Lg c) := by
    zify; rw [Sol.Tc.GemmOutE.aBase_eq (launchE_of hF) c, aBase_eq hF]; push_cast; ring
  have hB : Sol.Tc.GemmFragE.bBase (Sol.Tc.GemmEnvE.aOf Lg c) = Sol.Tc.GemmFragG.bBase (Sol.Tc.GemmEnvG.aOf Lg c) := by
    zify; rw [Sol.Tc.GemmOutE.bBase_eq (launchE_of hF) c, bBase_eq hF]; push_cast; ring
  rw [e, ← Sol.Tc.GemmFragE.srcT_eq (Sol.Tc.GemmLaunchE.inB_ok (launchE_of hF) c) ho hi',
    ← Sol.Tc.GemmFragG.srcT_eq (inB_ok hF c) ho hi', hA, hB]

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
  have hE := Cend_full Lg pC
  have h := Sol.Tc.GemmOutE.gemm_correctE_all (launchE_of hF) hM16
    (fun R k h => hA R k (by rwa [← Nat.mul_assoc])) (fun R k h => hB R k (by rwa [← Nat.mul_assoc])) hdisj hle8
    (by rw [hE]; push_cast; convert hregA using 2; ring) (by rw [hE]; push_cast; convert hregB using 2; ring)
    (by rw [hE]; exact hcut) regs hrun hfin b R Cc hb hR hCc he
  rw [CvalE_full, CvalE_full] at h
  convert h using 3; ring

end Sol.Tc.GemmOutG

namespace Sol.Tc.GemmGridG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmOutG Sol.Tc.GemmInstrG Sol.Tc.GemmEnvG
open Sol.Tc.GemmAddrG Sol.Tc.GemmInvG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge Sol.Tc.GemmLaunchG
open Sol.Tc.Gemm (body)

variable [GK] [Checks] [Sol.Tc.GemmRunE.GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

/-- The GEMM's grid theorem for a general launch: once every thread of every CTA has finished,
global memory's cells are disjoint, every output write's cell holds a value agreeing with its
symbolic value, and every other cell outside the writes holds what it held at launch. -/
theorem gemm_grid (hF : LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (c : Fin Lg.nctaid.size) o q cc, o < 128 → q ∈ cpaPos → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + (8192 * nT) * Lg.nctaid.x * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + (8192 * nT) * Lg.nctaid.y * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin Lg.nctaid.size) (i : Fin 128) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ W_all i → sw.RunsAt (envV Lg M₀ c i) M₀ a →
      ∃ (c' : Fin Lg.nctaid.size) (i' : Fin 128) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ W_all i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV Lg M₀ c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV Lg M₀ c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i) a →
      g_f.global.rd a = M₀.rd a) := by
  have hE := Cend_full Lg pC
  have hMbE : ∀ (c : Fin Lg.nctaid.size) o q cc, o < 128 → q ∈ cpaPos →
      Sol.Tc.GemmAddrE.szN (Sol.Tc.GemmEnvE.aOf Lg c) o q = 16 → cc < 8 → ∃ r : 𝕜,
        M₀.load (Sol.Tc.GemmAddrE.srcN (Sol.Tc.GemmEnvE.aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)) :=
    fun c o q cc ho hq _ hcc => by rw [srcN_full hF c ho hq]; exact hMb c o q cc ho hq hcc
  have hrA : (pA : ℤ) + (128 * nT) * (64 * Lg.nctaid.x : Nat) * Lg.nctaid.z ≤ pC ∨
      Sol.Tc.GemmGridE.Cend (Lg := Lg) (M := 64 * Lg.nctaid.x) (N := 64 * Lg.nctaid.y) (pC := pC) ≤ pA := by
    rw [hE]; push_cast; convert hregA using 2; ring
  have hrB : (pB : ℤ) + (128 * nT) * (64 * Lg.nctaid.y : Nat) * Lg.nctaid.z ≤ pC ∨
      Sol.Tc.GemmGridE.Cend (Lg := Lg) (M := 64 * Lg.nctaid.x) (N := 64 * Lg.nctaid.y) (pC := pC) ≤ pB := by
    rw [hE]; push_cast; convert hregB using 2; ring
  have hc := hcut
  rw [← hE] at hc
  obtain ⟨hd, -, hfr⟩ := Sol.Tc.GemmGridE.gemm_grid (launchE_of hF) hM16 hMbE hdisj hle8 hrA hrB hc regs hrun hfin
  refine ⟨hd, fun c i sw a hsw hr => ?_, fun a hf => hfr a fun c i sw b hsw hr => ?_⟩
  · -- the write's cell and value, against the memory `gemm_memE` gives
    obtain ⟨r, cc, hr64, hcc, he, rfl, hval⟩ := out_val hF c i hsw hr
    obtain ⟨hx, hy, hz⟩ := dim3_pos_lt c.isLt
    have h := Sol.Tc.GemmOutE.gemm_memE (launchE_of hF) hM16 hMbE hdisj hle8 hrA hrB hc regs hrun hfin
      (Lg.nctaid.pos c.val).z (64 * (Lg.nctaid.pos c.val).x + r) (64 * (Lg.nctaid.pos c.val).y + cc) hz (by omega) (by omega) (by omega)
    rw [CvalE_full, CvalE_full] at h
    refine ⟨c, i, sw, .pair (.num .bf16 ((CvalT Lg M₀ c r cc : 𝕜) : ExtReal 𝕜))
      (.num .bf16 ((CvalT Lg M₀ c r (cc + 1) : 𝕜) : ExtReal 𝕜)), hsw, rfl, hr, ?_, fun u hu => ?_⟩
    · rw [(w_all_facts hsw).1, CvalT_eq hF, CvalT_eq hF]
      convert h using 3; ring
    · rw [hval] at hu; cases hu; exact .refl _ _
  · -- the edge-tile trace's write goes to a cell the full-tile trace writes
    obtain ⟨r, cc, hr64, hcc, he, -, -, rfl, -⟩ := Sol.Tc.GemmOutE.out_val (launchE_of hF) c i hsw hr
    obtain ⟨i', sw', hsw', hr'⟩ := cover (M₀ := M₀) hF c r cc hr64 (by omega) he
    have := hf c i' sw' _ hsw' hr'
    rw [(w_all_facts hsw').1] at this
    rw [(Sol.Tc.GemmGridE.runs_at (launchE_of hF) hsw hr).1]
    convert this using 2 <;> simp only [Sol.Tc.GemmOutE.cAddrE, cAddr] <;> ring_nf

end Sol.Tc.GemmGridG
