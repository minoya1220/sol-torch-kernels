import Sol.TcAnyM.EnvT
import Sol.TcKS.GemmDecS

/-! # The GEMM's launch for `T` k-tiles and the soundness of its symbols

Any grid of full 64x64 tiles with batches: `m × n × z` CTAs of 128 threads (`m, n, z ≤ 128`),
`M = 64 m`, `N = 64 n`, `K = 64 T` (`3 ≤ T ≤ 1003`), raster 1, and the three tensors at 16-byte-aligned
bases below `2^40` (`LaunchT`). For CTA `c`, the symbol values `aOfT` (K's symbol at `T - 3`) are
within `Bd` (`inB_okT`) and the integer assignment they give thread `i` agrees with the valuation
`envT` (`conc_okT`), so the register map `rmG` and the branch decisions `decS T` are sound
(`hce_okT`, `hdec_okT`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.TcAnyM.ThreadM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc Sol.Tc.Poly

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A term that uses every integer parameter as an integer. -/
def paramSumT : SymTerm :=
  let pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
  Sol.TcKS.GemmRun.ps.foldr (fun p acc => .app2 (.ibin .add ⟨.b, .w64⟩) (pv p.1 p.2.1) acc) (.const 0)

def ET : KernelSummary :=
  { ntid := 128, params := Sol.TcKS.GemmRun.ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSumT }] }

theorem hpsET : ParamSpecsValid ET Sol.TcKS.GemmRun.ps := paramSpecsValid_of_check (by decide)

/-- The parameter values of the launch with `m × n` tiles, `T` k-tiles and bases `pA`, `pB`, `pC`. -/
def pvalLT (m n T pA pB pC : Nat) : Nat → Width → Option ℤ
  | 0, .w64 => some pA | 8, .w32 => some (64 * m) | 12, .w32 => some (64 * T)
  | 16, .w32 => some 1 | 20, .w32 => some (64 * T) | 24, .w32 => some (64 * (64 * T) * m)
  | 32, .w64 => some pB | 40, .w32 => some (64 * n) | 44, .w32 => some (64 * T)
  | 48, .w32 => some 1 | 52, .w32 => some (64 * T) | 56, .w32 => some (64 * (64 * T) * n)
  | 64, .w64 => some pC | 80, .w32 => some 1 | 84, .w32 => some (64 * n) | 88, .w32 => some (4096 * m * n)
  | 96, .w32 => some 1
  | _, _ => none

/-- The launches the symbolic trace is for, with `T` k-tiles. -/
structure LaunchT (L : Launch 𝕜) (T pA pB pC : Nat) : Prop where
  ntid : L.ntid = some Sol.TcKS.GemmRun.block
  cluster : L.cluster = ⟨1, 1, 1⟩
  z1 : 1 ≤ L.nctaid.z
  z2 : L.nctaid.z ≤ 128
  m1 : 1 ≤ L.nctaid.x
  m2 : L.nctaid.x ≤ 128
  n1 : 1 ≤ L.nctaid.y
  n2 : L.nctaid.y ≤ 128
  T3 : 3 ≤ T
  T4 : T ≤ 1003
  pA16 : pA % 16 = 0
  pB16 : pB % 16 = 0
  pC16 : pC % 16 = 0
  pAlt : pA < 2 ^ 40
  pBlt : pB < 2 ^ 40
  pClt : pC < 2 ^ 40
  param : ∀ off w z, pvalLT L.nctaid.x L.nctaid.y T pA pB pC off w = some z →
    MemRead.load L.param off w = some (.int z)

/-- The symbol values of CTA `c`: `aOf`, with K's symbol at `T - 3`. -/
def aOfT (L : Launch 𝕜) (T : Nat) (c : Fin L.nctaid.size) : Nat → Int := fun j =>
  match j with
  | 0 => (L.nctaid.pos c.val).x
  | 1 => (L.nctaid.pos c.val).y
  | 2 => (L.nctaid.x : Int) - 1 - (L.nctaid.pos c.val).x
  | 3 => (L.nctaid.y : Int) - 1 - (L.nctaid.pos c.val).y
  | 4 => (MemRead.intAt? L.param 0 .w64).getD 0 / 16
  | 5 => (MemRead.intAt? L.param 32 .w64).getD 0 / 16
  | 6 => (MemRead.intAt? L.param 64 .w64).getD 0 / 16
  | 7 => (L.nctaid.pos c.val).z
  | 8 => (L.nctaid.z : Int) - 1 - (L.nctaid.pos c.val).z
  | 9 => (T : Int) - 3
  | _ => 0

section
variable {L : Launch 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
include hF

theorem intAt_ofT {off : Nat} {w : Width} {z : ℤ} (h : pvalLT L.nctaid.x L.nctaid.y T pA pB pC off w = some z) :
    MemRead.intAt? L.param off w = some z := by
  simp [MemRead.intAt?, hF.param off w z h]

theorem param_fitsT {off : Nat} {w : Width} {z : ℤ} (h : pvalLT L.nctaid.x L.nctaid.y T pA pB pC off w = some z)
    (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hint := intAt_ofT hF h
  refine ⟨by simp [ParamFits, hint], ?_, ?_⟩ <;> simp only [paramInt, hint, Option.getD_some]
  · exact h0
  · exact h1

theorem launchFitsT : ET.LaunchFits Sol.TcKS.GemmRun.block L := by
  have hm := hF.m2; have hn := hF.n2; have hT := hF.T4
  refine ⟨hF.ntid, rfl, by omega, by omega, by have := hF.z2; omega, fun p hp => Or.inl ?_⟩
  simp only [ET, Sol.TcKS.GemmRun.ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  have hmn : L.nctaid.x * L.nctaid.y ≤ 128 * 128 := Nat.mul_le_mul hm hn
  have hTm : T * L.nctaid.x ≤ 1003 * 128 := Nat.mul_le_mul hT hm
  have hTn : T * L.nctaid.y ≤ 1003 * 128 := Nat.mul_le_mul hT hn
  have hA := hF.pAlt; have hB := hF.pBlt; have hC := hF.pClt
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine param_fitsT hF rfl ?_ ?_ <;> (try simp only [Width.bits]) <;> (try push_cast) <;>
      first | omega | nlinarith

theorem aOfT_9 (c : Fin L.nctaid.size) : aOfT L T c 9 = (T : Int) - 3 := rfl

/-- The symbols of CTA `c` are within their bounds. -/
theorem inB_okT (c : Fin L.nctaid.size) : InB Bd (aOfT L T c) := by
  obtain ⟨hx, hy, hz⟩ := dim3_pos_lt c.isLt
  have hm := hF.m2; have hn := hF.n2; have hzz := hF.z2; have hT3 := hF.T3; have hT4 := hF.T4
  have h4 := intAt_ofT hF (off := 0) (w := .w64) (z := pA) rfl
  have h5 := intAt_ofT hF (off := 32) (w := .w64) (z := pB) rfl
  have h6 := intAt_ofT hF (off := 64) (w := .w64) (z := pC) rfl
  have hA := hF.pAlt; have hB := hF.pBlt; have hC := hF.pClt
  intro j
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT, h4, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT, h5, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT, h6, Option.getD_some]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega
  · simp only [aOfT]; constructor <;> (try simp [Bd]) <;> omega

theorem pvalG_evalT (c : Fin L.nctaid.size) {off : Nat} {w : Width} {p : Poly} (h : pvalG off w = some p) :
    ∃ z, pvalLT L.nctaid.x L.nctaid.y T pA pB pC off w = some z ∧ eval (aOfT L T c) p = z := by
  obtain ⟨hx, hy, -⟩ := dim3_pos_lt c.isLt
  have h4 := intAt_ofT hF (off := 0) (w := .w64) (z := pA) rfl
  have h5 := intAt_ofT hF (off := 32) (w := .w64) (z := pB) rfl
  have h6 := intAt_ofT hF (off := 64) (w := .w64) (z := pC) rfl
  have hA := hF.pA16; have hB := hF.pB16; have hC := hF.pC16; have hT3 := hF.T3
  unfold pvalG at h
  split at h <;> (try cases h) <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [mP, nP, kP, eval_scale, eval_add, eval_mul, eval_atom, eval_const, aOfT,
      h4, h5, h6, Option.getD_some] <;> (try push_cast) <;> first | omega | ring1

theorem conc_okT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T0 m : Nat) (i : Fin 128) :
    Sol.ConcSound (ceG i.val (aOfT L T c)) (envT L M₀ c M T T0 m i) M₀ := by
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ceG, vmapT, vmap0] at h⟩
  simp only [ceG] at h
  cases x with
  | tid =>
    simp only [vmapT, Option.map_some, eval_const, Option.some.injEq] at h; subst h
    exact envT_tid L M₀ c M T T0 m i
  | param off w =>
    simp only [vmapT, vmap0] at h
    rcases hp : pvalG off w with _ | p <;> rw [hp] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq] at h; subst h
    obtain ⟨z, hz, he⟩ := pvalG_evalT hF c hp
    rw [he, envT_nonwarp L M₀ c M T T0 m i _ (by intros; simp)]
    exact hF.param off w z hz
  | sreg s =>
    rw [envT_nonwarp L M₀ c M T T0 m i _ (by intros; simp)]
    cases s <;> simp [vmapT, vmap0] at h <;> subst h <;>
      simp [gridEnvV, threadEnv, aOfT, eval_atom]
  | warpValue s p mm =>
    have hv : vmapT i.val (.warpValue s p mm) =
        if s = Sol.TcKS.GemmRun.shflSite ∧ p = 0 ∧ mm = 0 then some (const 0) else none := by
      rcases p with _ | p <;> rcases mm with _ | mm <;> simp [vmapT, vmap0]
    rw [hv] at h
    split_ifs at h with hs
    · obtain ⟨rfl, rfl, rfl⟩ := hs
      simp only [Option.map_some, eval_const, Option.some.injEq] at h; subst h
      exact envT_shfl L M₀ c M T T0 m i
    · simp at h
  | _ => simp [vmapT, vmap0] at h

/-- The branch decisions for `T` k-tiles are sound for the valuation (`hdec`). -/
theorem hdec_okT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T0 m : Nat) (i : Fin 128) :
    ∀ g b, decS T g = some b → g.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int (if b then 1 else 0)) :=
  decS_sound i.isLt (inB_okT hF c) (aOfT_9 hF c) (conc_okT hF M₀ c M T0 m i)

/-- The register map is sound for the valuation. -/
theorem hce_okT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T0 m : Nat) (i : Fin 128) :
    Sol.RegMapSound rmG (envT L M₀ c M T T0 m i) M₀ :=
  rmG_sound i.isLt (inB_okT hF c) (conc_okT hF M₀ c M T0 m i)

end

end Sol.TcAnyM.ThreadM
