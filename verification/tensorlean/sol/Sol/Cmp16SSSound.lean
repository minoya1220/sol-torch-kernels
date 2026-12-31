import Sol.Cmp16SSEval
import Sol.GridCore

/-! # Per-thread soundness for symbolic shapes -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.Cmp16SS
open N IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

structure Sh where
  cx : ℤ
  tid : ℤ
  a : ℤ
  b : ℤ
  o : ℤ
  n : ℤ
  W : ℤ
  T : ℤ
  sa : ℤ
  sb : ℤ
  so : ℤ
  ssa : ℤ
  ssb : ℤ

def Sh.t (s : Sh) : ℤ := 256 * s.cx + s.tid
def Sh.q (s : Sh) : ℤ := s.t / s.W
def Sh.r (s : Sh) : ℤ := s.t % s.W
def Sh.P (s : Sh) : ℤ := s.o + s.q * s.so
def Sh.A (s : Sh) : ℤ := s.a + 2 * (s.q * s.sa)
def Sh.B (s : Sh) : ℤ := s.b + 2 * (s.q * s.sb)

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure Cmp16Launch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssa ssb : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  p6 : MemRead.load L.param 36 .w32 = some (.int p36)
  psa : MemRead.load L.param 40 .w32 = some (.int sa)
  psb : MemRead.load L.param 44 .w32 = some (.int sb)
  pso : MemRead.load L.param 48 .w32 = some (.int so)
  pssa : MemRead.load L.param 52 .w32 = some (.int ssa)
  pssb : MemRead.load L.param 56 .w32 = some (.int ssb)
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
  ssa0 : 0 ≤ ssa
  ssa1 : ssa < 2 ^ 31
  ssb0 : 0 ≤ ssb
  ssb1 : ssb < 2 ^ 31
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  o8 : o % 8 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 64 < 2 ^ 62
  oEnd : o + (T / W) * so + 8 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 10 ≤ o ∨ o + (T / W) * so + 8 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 10 ≤ o ∨ o + (T / W) * so + 8 * W + 8 ≤ b

def shape (a b o n W T sa sb so ssa ssb : ℤ) (c i : ℕ) : Sh := ⟨c, i, a, b, o, n, W, T, sa, sb, so, ssa, ssb⟩
def cell16 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w16) x

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

theorem Cmp16Launch.loaded (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) : (params a b o n W T p36 sa sb so ssa ssb).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.sb0; have := qle hL.W1 hL.T0 hL.so0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssa0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ssb0
  have aEnd := hL.aEnd; simp only [mul_assoc] at aEnd
  have bEnd := hL.bEnd; simp only [mul_assoc] at bEnd
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so ssa ssb := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo (by linear_combination hL.oEnd) hL.o8 hL.so8 rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa (by linear_combination hL.aEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.b0 hL.sb0 hL.sb1 hL.qb (by linear_combination hL.bEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 hL.ssa0 hL.ssa1,
    .of hL.W1 ht0 hL.ssb0 hL.ssb1⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {cmp : Fn2} (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel cmp).Ok ((params a b o n W T p36 sa sb so ssa ssb).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 1 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 1 * (T / W * so) + 8 * W) 8 := by
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
  have sepA := hL.sepA; have sepB := hL.sepB
  try simp only [mul_assoc] at sepA sepB
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 8 henv h

end
end Sol.Cmp16SS
