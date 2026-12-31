import Sol.T16SEval
import Sol.AddSymSound
import Sol.UsBSound
import Sol.AddSymTheorem
import Sol.T16Theorem
import Sol.GridCore

/-! # Per-thread soundness for the 16-bit three-input kernel with all inputs strided, symbolic shapes

The strided 16-bit one-input proof (`UsBSound.lean`) with a second and a third strided input, as
`UsBBSound.lean` with one more. Shapes are `AddSym.Sh` with the output in every pointer field; each
input's pointer, row stride and element step are launch constants (`T16SEval.lean`). Only the output
must be aligned. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16S
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P shape)
open Sol.UsB (Sh.AS cell16)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure T16SLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so ssa ssb sse : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  pe : MemRead.load L.param 16 .w64 = some (.int e)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p6 : MemRead.load L.param 44 .w32 = some (.int p44)
  psa : MemRead.load L.param 48 .w32 = some (.int sa)
  psb : MemRead.load L.param 52 .w32 = some (.int sb)
  pse : MemRead.load L.param 56 .w32 = some (.int se)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  pssa : MemRead.load L.param 64 .w32 = some (.int ssa)
  pssb : MemRead.load L.param 68 .w32 = some (.int ssb)
  psse : MemRead.load L.param 72 .w32 = some (.int sse)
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
  se0 : 0 ≤ se
  so0 : 0 ≤ so
  ssa0 : 0 ≤ ssa
  ssb0 : 0 ≤ ssb
  sse0 : 0 ≤ sse
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  se1 : se < 2 ^ 31
  so1 : so < 2 ^ 31
  ssa1 : ssa < 2 ^ 31
  ssb1 : ssb < 2 ^ 31
  sse1 : sse < 2 ^ 31
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 64 < 2 ^ 62
  eEnd : e + 2 * ((T / W) * se) + 2 * ((8 * W) * sse) + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepE : e + 2 * ((T / W) * se) + 2 * ((8 * W) * sse) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ e

/-- The 32-bit store of a full window: `ht` of input elements `2 j` and `2 j + 1` of each input. -/
def hk (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm)
    (a0 b0 e0 a1 b1 e1 : SymTerm) : SymTerm :=
  ht (cell16 a0) (cell16 b0) (cell16 e0) (cell16 a1) (cell16 b1) (cell16 e1)

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa ssb sse : ℤ}

theorem T16SLaunch.loaded (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) : (params a b e o n W T p44 sa sb se so ssa ssb sse).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.sb0; have := qle hL.W1 hL.T0 hL.se0
  have := qle hL.W1 hL.T0 hL.so0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssa0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssb0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.sse0
  have aEnd := hL.aEnd; simp only [mul_assoc] at aEnd
  have bEnd := hL.bEnd; simp only [mul_assoc] at bEnd
  have eEnd := hL.eEnd; simp only [mul_assoc] at eEnd
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so ssa ssb sse := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o16 hL.so8 rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa (by linear_combination hL.aEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.b0 hL.sb0 hL.sb1 hL.qb (by linear_combination hL.bEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.e0 hL.se0 hL.se1 hL.qe (by linear_combination hL.eEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 hL.ssa0 hL.ssa1,
    .of hL.W1 ht0 hL.ssb0 hL.ssb1,
    .of hL.W1 ht0 hL.sse0 hL.sse1⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {ut : SymTerm → SymTerm → SymTerm → SymTerm} {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm} (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (htT : 256 * (c.val : ℤ) + i.val < T) :
    (kernel ut ht).Ok ((params a b e o n W T p44 sa sb se so ssa ssb sse).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 2 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 2 * (T / W * so) + 16 * W) 16 := by
  have h := facts hL c i htT
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
  have sepA := hL.sepA; have sepB := hL.sepB; have sepE := hL.sepE
  try simp only [mul_assoc] at sepA sepB sepE
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 8 henv h

end
end Sol.T16S
