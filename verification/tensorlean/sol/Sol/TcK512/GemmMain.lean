import Sol.Tc.GemmErrE
import Sol.Tc.GemmFull
import Sol.TcK512.GemmChk
import Sol.TcK512.GemmChkE


/-! # The GEMM at K = 512

The four results for K = 512: the proofs shared by every K (`Sol.Tc.GemmOutG`, `GemmErrG`, `GemmOutE`, `GemmErrE`),
applied to this K's recorded trace (`GemmLit`, `GemmLitE`) and its kernel checks (`GemmChk`, `GemmChkE`). -/

namespace Sol.TcK512.GemmOutG
open Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmFragG Sol.Tc.GemmGridG
open Sol.Tc.GemmLaunchG Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

/-- The full-tile GEMM is exact at K = 512 (`Sol.Tc.GemmOutG.gemm_correct_all` says it for every K). -/
theorem gemm_correct (hF : LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < 512 → ∃ v : 𝕜, M₀.load (pA + 2 * (512 * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < 512 → ∃ v : 𝕜, M₀.load (pB + 2 * (512 * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 65536 * Lg.nctaid.x * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 65536 * Lg.nctaid.y * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init Sol.Tc.Gemm.body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < Lg.nctaid.z → R < 64 * Lg.nctaid.x → Cc < 64 * Lg.nctaid.y → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * b) + R) + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + Cc) : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + (Cc + 1)) : 𝕜) : ExtReal 𝕜))⟩ :=
  Sol.Tc.GemmOutG.gemm_correct_all hF hM16 hA hB hdisj hle8 hregA hregB hcut regs hrun hfin

end Sol.TcK512.GemmOutG

namespace Sol.TcK512.GemmErrG
open Sol.Tc.GemmErrG Sol.Tc.MmaErr
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG Sol.Tc.GemmFragG
open Sol.Tc.GemmGridG Sol.Tc.GemmOutG
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmLaunchG Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

/-- The full-tile GEMM is within a float tolerance at K = 512 (`Sol.Tc.GemmErrG.gemm_tol_all` says it for every K). -/
theorem gemm_tol (hF : LaunchG Lg pA pB pC) (U : Unspecified 𝕜) (htc : MmaBf16 U) (amax : 𝕜)
    (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAg : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < 512 → |bfR M₀ (pA + 2 * (512 * R + k))| ≤ amax)
    (hBg : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < 512 → |bfR M₀ (pB + 2 * (512 * R + k))| ≤ amax)
    (c : Fin Lg.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all i)
    {a : Nat} (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ a = cAddr Lg pC c r cc ∧
      let R := 64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r)
      let Cc := 64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc)
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envH U Lg M₀ c i) M₀ = some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalG M₀ pA pB R Cc| ≤ tolT amax (SG M₀ pA pB R Cc) (CvalG M₀ pA pB R Cc) ∧
        |h1 - CvalG M₀ pA pB R (Cc + 1)| ≤ tolT amax (SG M₀ pA pB R (Cc + 1)) (CvalG M₀ pA pB R (Cc + 1)) :=
  Sol.Tc.GemmErrG.gemm_tol_all hF U htc amax ham0 ham hAg hBg c i hsw hr

end Sol.TcK512.GemmErrG

namespace Sol.TcK512.GemmOutE
open Sol.Tc.GemmOutE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.GemmFragE Sol.Tc.GemmGridE
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmLaunchE Sol.Tc.GemmInstrE PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {L : Launch 𝕜} {M₀ : Mem 𝕜} {M N pA pB pC : Nat}

/-- The GEMM with partial edge tiles is exact at K = 512 (`Sol.Tc.GemmOutE.gemm_correctE_all` says it for every K). -/
theorem gemm_correctE (hF : LaunchE L M N pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < M * L.nctaid.z → k < 512 → ∃ v : 𝕜, M₀.load (pA + 2 * (512 * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < N * L.nctaid.z → k < 512 → ∃ v : 𝕜, M₀.load (pB + 2 * (512 * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 1024 * M * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 1024 * N * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := L) (M := M) (N := N) (pC := pC)))
    (regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.Tc.Gemm.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < L.nctaid.z → R < M → Cc < N → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (M * N * b + R * N + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalE M₀ M N pA pB b R Cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalE M₀ M N pA pB b R (Cc + 1) : 𝕜) : ExtReal 𝕜))⟩ :=
  Sol.Tc.GemmOutE.gemm_correctE_all hF hM16 hA hB hdisj hle8 hregA hregB hcut regs hrun hfin

end Sol.TcK512.GemmOutE

namespace Sol.TcK512.GemmErrE
open Sol.Tc.GemmErrE
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.GemmFragE Sol.Tc.GemmOutE
open Sol.Tc.GemmErrG (tolT)
open Sol.Tc.MmaErr (MmaBf16)
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmLaunchE Sol.Tc.GemmInstrE Sol.Tc.GemmGridE PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
  {L : Launch 𝕜} {M₀ : Mem 𝕜} {M N pA pB pC : Nat}

/-- The GEMM with partial edge tiles is within a float tolerance at K = 512 (`Sol.Tc.GemmErrE.gemm_tolE_all` says it for every K). -/
theorem gemm_tolE (hF : LaunchE L M N pA pB pC) (U : Unspecified 𝕜) (htc : MmaBf16 U) (amax : 𝕜)
    (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAg : ∀ R k, R < M * L.nctaid.z → k < 512 → |bfR M₀ (pA + 2 * (512 * R + k))| ≤ amax)
    (hBg : ∀ R k, R < N * L.nctaid.z → k < 512 → |bfR M₀ (pB + 2 * (512 * R + k))| ≤ amax)
    (c : Fin L.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all (mvL L c) i)
    {a : Nat} (hr : sw.RunsAt (envV L M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧
      64 * (L.nctaid.pos c.val).x + r < M ∧ 64 * (L.nctaid.pos c.val).y + cc + 1 < N ∧
      a = cAddrE L M N pC c r cc ∧
      let b := (L.nctaid.pos c.val).z
      let R := 64 * (L.nctaid.pos c.val).x + r
      let Cc := 64 * (L.nctaid.pos c.val).y + cc
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envH U L M₀ c i) M₀ = some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalE M₀ M N pA pB b R Cc| ≤ tolT amax (SE M₀ M N pA pB b R Cc) (CvalE M₀ M N pA pB b R Cc) ∧
        |h1 - CvalE M₀ M N pA pB b R (Cc + 1)| ≤
          tolT amax (SE M₀ M N pA pB b R (Cc + 1)) (CvalE M₀ M N pA pB b R (Cc + 1)) :=
  Sol.Tc.GemmErrE.gemm_tolE_all hF U htc amax ham0 ham hAg hBg c i hsw hr

end Sol.TcK512.GemmErrE
