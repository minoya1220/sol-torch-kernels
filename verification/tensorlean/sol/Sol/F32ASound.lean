import Sol.F32AEval
import Sol.F32Sound
import Sol.F32BSound
import Sol.F32Theorem
import Sol.GridCore

/-! # Per-thread soundness for the fp32 kernel with a broadcast first input, symbolic shapes

`F32BSound.lean` for the kernel whose FIRST input is broadcast. Here the launch's `a`, `sa` are the
vector input's pointer and row stride (parameters 8 and 44, the second torch input) and `b`, `sb` the
broadcast input's (parameters 0 and 40, the first torch input); the thread's environment is
`envA` (`F32AEval.lean`), and all address facts come from `F32B` through it. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32A
open N IntEval
open Sol.F32B (bS)
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell32 lo64 hi64)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32ALaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 8 .w64 = some (.int a)
  pb : MemRead.load L.param 0 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  p6 : MemRead.load L.param 36 .w32 = some (.int p36)
  psa : MemRead.load L.param 44 .w32 = some (.int sa)
  psb : MemRead.load L.param 40 .w32 = some (.int sb)
  pso : MemRead.load L.param 48 .w32 = some (.int so)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p360 : 0 ≤ p36
  p361 : p36 < 2 ^ 32
  sa0 : 0 ≤ sa
  sb0 : 0 ≤ sb
  so0 : 0 ≤ so
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  so1 : so < 2 ^ 31
  sa4 : sa % 4 = 0
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

def shape (a b o n W T sa sb so : ℤ) (c i : ℕ) : Sh := ⟨c, i, a, b, o, n, W, T, sa, sb, so⟩
def cell32 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w32) x

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

theorem F32ALaunch.loaded (hL : F32ALaunch L G a b o n W T p36 sa sb so) : (params a b o n W T p36 sa sb so).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.sb0; have := qle hL.W1 hL.T0 hL.so0
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : F32ALaunch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o16 hL.so4 rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa hL.aEnd hL.a16 hL.sa4 rfl,
    .of hL.W1 ht0 ht hL.b0 hL.sb0 hL.sb1 hL.qb hL.bEnd (Int.emod_one _) (Int.emod_one _) rfl⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {ut : SymTerm → SymTerm → SymTerm} {vf : Nat → SymTerm → SymTerm → SymTerm} (hL : F32ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel ut vf).Ok ((params a b o n W T p36 sa sb so).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 4 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 4 * (T / W * so) + 16 * W) 16 := by
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
  have sepA := hL.sepA; have sepB := hL.sepB
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 4 henv h

end
end Sol.F32A
