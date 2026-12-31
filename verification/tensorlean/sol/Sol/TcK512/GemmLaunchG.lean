import Sol.TcK512.GemmCtaVG
import Sol.TcK512.GemmRmG

/-! # The GEMM's general launch and the soundness of its symbols

Any grid of full 64x64 tiles: `m × n × 1` CTAs of 128 threads (`m, n ≤ 128`), `M = 64 m`, `N = 64 n`,
`K = 256`, one batch, raster 1, and the three tensors at 16-byte-aligned bases below `2^40`
(`LaunchG`). For CTA `c`, the symbol values `aOf L c` are within `Bd` (`inB_ok`) and the integer
assignment they give thread `i` agrees with the valuation (`conc_ok`), so the register map `rmG`
and the branch decisions `decAllG` are sound (`hce_ok`, `hdec_ok`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.TcK512.GemmLaunchG
open Sol.Tc
open Sol.TcK512.GemmRunG Sol.TcK512.GemmEnvG Sol.Tc.SymTc Sol.TcK512.GemmPosG Sol.Tc.Poly

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A term that uses every integer parameter as an integer, so that `E` marks them as integer
parameters. -/
def paramSum : SymTerm :=
  let pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
  ps.foldr (fun p acc => .app2 (.ibin .add ⟨.b, .w64⟩) (pv p.1 p.2.1) acc) (.const 0)

def E : KernelSummary :=
  { ntid := 128, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The parameter bytes of the launch with `m × n` tiles and bases `pA`, `pB`, `pC`. -/
def pvalL (m n pA pB pC : Nat) : Nat → Width → Option ℤ
  | 0, .w64 => some pA | 8, .w32 => some (64 * m) | 12, .w32 => some Sol.TcK512.GemmRun.KK
  | 16, .w32 => some 1 | 20, .w32 => some Sol.TcK512.GemmRun.KK | 24, .w32 => some (64 * Sol.TcK512.GemmRun.KK * m)
  | 32, .w64 => some pB | 40, .w32 => some (64 * n) | 44, .w32 => some Sol.TcK512.GemmRun.KK
  | 48, .w32 => some 1 | 52, .w32 => some Sol.TcK512.GemmRun.KK | 56, .w32 => some (64 * Sol.TcK512.GemmRun.KK * n)
  | 64, .w64 => some pC | 80, .w32 => some 1 | 84, .w32 => some (64 * n) | 88, .w32 => some (4096 * m * n)
  | 96, .w32 => some 1
  | _, _ => none

/-- The launches the symbolic trace is for. -/
structure LaunchG (L : Launch 𝕜) (pA pB pC : Nat) : Prop where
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
  param : ∀ off w z, pvalL L.nctaid.x L.nctaid.y pA pB pC off w = some z → MemRead.load L.param off w = some (.int z)

section
variable {L : Launch 𝕜} {pA pB pC : Nat} (hF : LaunchG L pA pB pC)
include hF

theorem intAt_of {off : Nat} {w : Width} {z : ℤ} (h : pvalL L.nctaid.x L.nctaid.y pA pB pC off w = some z) :
    MemRead.intAt? L.param off w = some z := by
  simp [MemRead.intAt?, hF.param off w z h]

theorem param_fits {off : Nat} {w : Width} {z : ℤ} (h : pvalL L.nctaid.x L.nctaid.y pA pB pC off w = some z)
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
  have hmn : L.nctaid.x * L.nctaid.y ≤ 128 * 128 := Nat.mul_le_mul hm hn
  have hA := hF.pAlt; have hB := hF.pBlt; have hC := hF.pClt
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine param_fits hF rfl ?_ ?_ <;> (try simp only [Width.bits, Sol.TcK512.GemmRun.KK]) <;> (try push_cast) <;>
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
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h4, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h5, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf, h6, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOf]; constructor <;> (try simp [Bd]) <;> omega

theorem pvalG_eval (c : Fin L.nctaid.size) {off : Nat} {w : Width} {p : Poly} (h : pvalG off w = some p) :
    ∃ z, pvalL L.nctaid.x L.nctaid.y pA pB pC off w = some z ∧ eval (aOf L c) p = z := by
  obtain ⟨hx, hy, -⟩ := dim3_pos_lt c.isLt
  have h4 := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have h5 := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have h6 := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have hA := hF.pA16; have hB := hF.pB16; have hC := hF.pC16
  unfold pvalG at h
  split at h <;> (try cases h) <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [mP, nP, eval_scale, eval_add, eval_mul, eval_atom, eval_const, aOf, h4, h5, h6, Option.getD_some,
      Sol.TcK512.GemmRun.KK] <;> (try push_cast) <;> first | omega | ring1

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

/-- The branch decisions are sound for the valuation (`hdec`). -/
theorem hdec_ok (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    ∀ g b, decAllG g = some b → g.evalVal (envV L M₀ c i) M₀ = some (.int (if b then 1 else 0)) :=
  decAllG_sound i.isLt (inB_ok hF c) (conc_ok hF M₀ c i)

theorem hce_ok (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) :
    Sol.RegMapSound rmG (envV L M₀ c i) M₀ :=
  rmG_sound i.isLt (inB_ok hF c) (conc_ok hF M₀ c i)

end

end Sol.TcK512.GemmLaunchG
