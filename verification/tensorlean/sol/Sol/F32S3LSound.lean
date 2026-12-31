import Sol.F32S3LEval
import Sol.F32Sound
import Sol.F32SSound
import Sol.F32Theorem
import Sol.F32TTheorem
import Sol.GridCore

/-! # Per-thread soundness for the fp32 three-input kernel with all inputs strided, symbolic shapes

A copy of `F32S3Sound.lean` with separate value functions for full windows (`vt`) and the tail (`bt`).

The strided one-input proof (`F32SSound.lean`) with two more strided inputs. Shapes are `F32.Sh` with the
output in every pointer field; each input's pointer, row stride and element step are launch constants
(`F32S3Eval.lean`). Only the output must be aligned. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32S3L
open Sol.F32S3.N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P shape cell32)
open Sol.F32S (Sh.AS)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32S3Launch (L : Launch 𝕜) (G : ℕ) (a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  pc : MemRead.load L.param 16 .w64 = some (.int d)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p7 : MemRead.load L.param 44 .w32 = some (.int p44)
  psa : MemRead.load L.param 48 .w32 = some (.int sa)
  psb : MemRead.load L.param 52 .w32 = some (.int sb)
  psc : MemRead.load L.param 56 .w32 = some (.int sd)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  pssa : MemRead.load L.param 64 .w32 = some (.int ssa)
  pssb : MemRead.load L.param 68 .w32 = some (.int ssb)
  pssc : MemRead.load L.param 72 .w32 = some (.int ssd)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p440 : 0 ≤ p44
  p441 : p44 < 2 ^ 32
  sa0 : 0 ≤ sa
  sb0 : 0 ≤ sb
  sc0 : 0 ≤ sd
  so0 : 0 ≤ so
  ssa0 : 0 ≤ ssa
  ssb0 : 0 ≤ ssb
  ssc0 : 0 ≤ ssd
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  sc1 : sd < 2 ^ 31
  so1 : so < 2 ^ 31
  ssa1 : ssa < 2 ^ 31
  ssb1 : ssb < 2 ^ 31
  ssc1 : ssd < 2 ^ 31
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ d
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qc : (T / W) * sd < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 64 < 2 ^ 62
  cEnd : d + 4 * ((T / W) * sd) + 4 * ((4 * W) * ssd) + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepC : d + 4 * ((T / W) * sd) + 4 * ((4 * W) * ssd) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ d

section
variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

theorem F32S3Launch.loaded (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) : (params a b d o n W T p44 sa sb sd so ssa ssb ssd).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.sb0; have := qle hL.W1 hL.T0 hL.sc0
  have := qle hL.W1 hL.T0 hL.so0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssa0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssb0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssc0
  have aEnd := hL.aEnd; simp only [mul_assoc] at aEnd
  have bEnd := hL.bEnd; simp only [mul_assoc] at bEnd
  have cEnd := hL.cEnd; simp only [mul_assoc] at cEnd
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b d o n W T sa sb sd so ssa ssb ssd := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o16 hL.so4 rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa (by linear_combination hL.aEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.b0 hL.sb0 hL.sb1 hL.qb (by linear_combination hL.bEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.c0 hL.sc0 hL.sc1 hL.qc (by linear_combination hL.cEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 hL.ssa0 hL.ssa1,
    .of hL.W1 ht0 hL.ssb0 hL.ssb1,
    .of hL.W1 ht0 hL.ssc0 hL.ssc1⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {bt vt : SymTerm → SymTerm → SymTerm → SymTerm} (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel bt vt).Ok ((params a b d o n W T p44 sa sb sd so ssa ssb ssd).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 4 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 4 * (T / W * so) + 16 * W) 16 := by
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
  have sepA := hL.sepA; have sepB := hL.sepB; have sepC := hL.sepC
  try simp only [mul_assoc] at sepA sepB sepC
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 4 henv h

end
end Sol.F32S3L
