import Sol.Tc.GemmCtaVE
import Sol.Tc.GemmGuardE
import Sol.Tc.GemmLaunchG

/-! # The GEMM's launch with partial edge tiles and the soundness of its symbols

Any `M` and any `N` that is a multiple of 8: `m × n × z` CTAs of 128 threads (`m, n, z ≤ 128`),
`64 (m - 1) < M ≤ 64 m`, `64 (n - 1) < N ≤ 64 n`, `K = 64 nT`, raster 1, and the three tensors at
16-byte-aligned bases below `2^40` (`LaunchE`). For CTA `c`, the symbol values `aOf L c` are within `Bd` (`inB_ok`) and the integer
assignment they give thread `i` agrees with the valuation (`conc_ok`), so the register map `rmG`
and each thread's branch decisions `decV (mvOf …)` are sound (`hce_ok`, `hdec_ok`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.Tc.GemmLaunchE
open Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.SymTc Sol.Tc.Poly
open Sol.Tc.GemmLaunchG (paramSum E hpsE)

set_option linter.unusedSectionVars false
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The parameter bytes of the launch with sizes `M`, `N` and bases `pA`, `pB`, `pC`. -/
def pvalL (M N pA pB pC : Nat) : Nat → Width → Option ℤ
  | 0, .w64 => some pA | 8, .w32 => some M | 12, .w32 => some GK.KK
  | 16, .w32 => some 1 | 20, .w32 => some GK.KK | 24, .w32 => some (GK.KK * M)
  | 32, .w64 => some pB | 40, .w32 => some N | 44, .w32 => some GK.KK
  | 48, .w32 => some 1 | 52, .w32 => some GK.KK | 56, .w32 => some (GK.KK * N)
  | 64, .w64 => some pC | 80, .w32 => some 1 | 84, .w32 => some N | 88, .w32 => some (M * N)
  | 96, .w32 => some 1
  | _, _ => none

/-- The launches the symbolic trace is for. -/
structure LaunchE (L : Launch 𝕜) (M N pA pB pC : Nat) : Prop where
  ntid : L.ntid = some block
  cluster : L.cluster = ⟨1, 1, 1⟩
  z1 : 1 ≤ L.nctaid.z
  z2 : L.nctaid.z ≤ 128
  m1 : 1 ≤ L.nctaid.x
  m2 : L.nctaid.x ≤ 128
  n1 : 1 ≤ L.nctaid.y
  n2 : L.nctaid.y ≤ 128
  pA16 : pA % 16 = 0
  pB16 : pB % 16 = 0
  pC16 : pC % 16 = 0
  pAlt : pA < 2 ^ 40
  pBlt : pB < 2 ^ 40
  pClt : pC < 2 ^ 40
  Mlo : 64 * (L.nctaid.x - 1) < M
  Mhi : M ≤ 64 * L.nctaid.x
  Nlo : 64 * (L.nctaid.y - 1) < N
  Nhi : N ≤ 64 * L.nctaid.y
  N8 : N % 8 = 0
  param : ∀ off w z, pvalL M N pA pB pC off w = some z → MemRead.load L.param off w = some (.int z)

section
variable {L : Launch 𝕜} {M N pA pB pC : Nat} (hF : LaunchE L M N pA pB pC)
include hF

theorem intAt_of {off : Nat} {w : Width} {z : ℤ} (h : pvalL M N pA pB pC off w = some z) :
    MemRead.intAt? L.param off w = some z := by
  simp [MemRead.intAt?, hF.param off w z h]

theorem param_fits {off : Nat} {w : Width} {z : ℤ} (h : pvalL M N pA pB pC off w = some z)
    (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hint := intAt_of hF h
  refine ⟨by simp [ParamFits, hint], ?_, ?_⟩ <;> simp only [paramInt, hint, Option.getD_some]
  · exact h0
  · exact h1

theorem launchFits : E.LaunchFits block L := by
  have hm := hF.m2; have hn := hF.n2
  refine ⟨hF.ntid, rfl, by omega, by omega, by have := hF.z2; omega, fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hmn : M * N ≤ (64 * 128) * (64 * 128) := Nat.mul_le_mul (by have := hF.Mhi; omega) (by have := hF.Nhi; omega)
  have hM := hF.Mhi; have hN := hF.Nhi
  have hA := hF.pAlt; have hB := hF.pBlt; have hC := hF.pClt
  have hT := nT_le
  have hTM : nT * M ≤ 8 * (64 * 128) := Nat.mul_le_mul hT (by omega)
  have hTN : nT * N ≤ 8 * (64 * 128) := Nat.mul_le_mul hT (by omega)
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine param_fits hF rfl ?_ ?_ <;> (try simp only [Width.bits, KK_eq, mul_assoc]) <;> (try push_cast) <;>
      first | omega | nlinarith

/-- The symbols of CTA `c` are within their bounds. -/
theorem inB_ok (c : Fin L.nctaid.size) : InB Bd (aOf L c) := by
  obtain ⟨hx, hy, hz⟩ := dim3_pos_lt c.isLt
  have hm := hF.m2; have hn := hF.n2; have hzz := hF.z2
  have h4 := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have h5 := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have h6 := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have hA := hF.pAlt; have hB := hF.pBlt; have hC := hF.pClt
  intro j
  have h8 := intAt_of hF (off := 8) (w := .w32) (z := M) rfl
  have h40 := intAt_of hF (off := 40) (w := .w32) (z := N) rfl
  have hMl := hF.Mlo; have hMh := hF.Mhi; have hNl := hF.Nlo; have hNh := hF.Nhi; have hN8 := hF.N8
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h4, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h5, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h6, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h8, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h40, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega

theorem pvalG_eval (c : Fin L.nctaid.size) {off : Nat} {w : Width} {p : Poly} (h : pvalG off w = some p) :
    ∃ z, pvalL M N pA pB pC off w = some z ∧ eval (aOf L c) p = z := by
  obtain ⟨hx, hy, -⟩ := dim3_pos_lt c.isLt
  have h4 := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have h5 := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have h6 := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have hA := hF.pA16; have hB := hF.pB16; have hC := hF.pC16
  have h8 := intAt_of hF (off := 8) (w := .w32) (z := M) rfl
  have h40 := intAt_of hF (off := 40) (w := .w32) (z := N) rfl
  have hMl := hF.Mlo; have hMh := hF.Mhi; have hNl := hF.Nlo; have hNh := hF.Nhi; have hN8 := hF.N8
  have eM : 64 * ((L.nctaid.pos c.val).x + ((L.nctaid.x : Int) - 1 - (L.nctaid.pos c.val).x)) +
      (1 + ((M : Int) - 1 - 64 * ((L.nctaid.x : Int) - 1))) = M := by ring
  have eN : 64 * ((L.nctaid.pos c.val).y + ((L.nctaid.y : Int) - 1 - (L.nctaid.pos c.val).y)) +
      (8 + 8 * (((N : Int) - 8 - 64 * ((L.nctaid.y : Int) - 1)) / 8)) = N := by omega
  unfold pvalG at h
  split at h <;> (try cases h) <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [mP, nP, eval_scale, eval_add, eval_mul, eval_atom, eval_const, aOf, h4, h5, h6, h8, h40,
      Option.getD_some, KK_eq, eM, eN] <;> (try push_cast) <;> first | omega | ring1

theorem conc_ok (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    Sol.ConcSound (ceG i.val (aOf L c)) (envV L M₀ c i) M₀ := by
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ceG, vmapT, vmap0] at h⟩
  simp only [ceG] at h
  cases x with
  | tid =>
    simp only [vmapT, Option.map_some, eval_const, Option.some.injEq] at h; subst h
    exact envV_tid L M₀ c i
  | param off w =>
    simp only [vmapT, vmap0] at h
    rcases hp : pvalG off w with _ | p <;> rw [hp] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq] at h; subst h
    obtain ⟨z, hz, he⟩ := pvalG_eval hF c hp
    rw [he, envV_nonwarp L M₀ c i _ (by intros; simp)]
    exact hF.param off w z hz
  | sreg s =>
    rw [envV_nonwarp L M₀ c i _ (by intros; simp)]
    cases s <;> simp [vmapT, vmap0] at h <;> subst h <;>
      simp [gridEnvV, threadEnv, aOf, eval_atom]
  | warpValue s p m =>
    have hv : vmapT i.val (.warpValue s p m) =
        if s = shflSite ∧ p = 0 ∧ m = 0 then some (const 0) else none := by
      rcases p with _ | p <;> rcases m with _ | m <;> simp [vmapT, vmap0]
    rw [hv] at h
    split_ifs at h with hs
    · obtain ⟨rfl, rfl, rfl⟩ := hs
      simp only [Option.map_some, eval_const, Option.some.injEq] at h; subst h
      exact envV_shfl L M₀ c i
    · simp at h
  | _ => simp [vmapT, vmap0] at h

/-- Each thread's branch decisions are sound for the valuation (`hdec`). -/
theorem hdec_ok (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    ∀ g b, decV (mvOf (aOf L c) i.val) g = some b → g.evalVal (envV L M₀ c i) M₀ = some (.int (if b then 1 else 0)) :=
  decV_sound i.isLt (inB_ok hF c) (conc_ok hF M₀ c i)

theorem hce_ok (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    Sol.RegMapSound rmG (envV L M₀ c i) M₀ :=
  rmG_sound i.isLt (inB_ok hF c) (conc_ok hF M₀ c i)

end

end Sol.Tc.GemmLaunchE
