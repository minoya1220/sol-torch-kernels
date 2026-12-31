import Sol.F32OEval
import Sol.F32Sound
import Sol.F32Theorem
import Sol.GridCore

/-! # Per-thread soundness for the fp32 two-input kernel with two outer dimensions, symbolic shapes

The one-outer-dimension proof (`F32Sound.lean`) with per-thread shapes: thread `(c, i)`'s shape has its
row starts as input pointers and input strides 0 (`shapeO`), and the launch's extra constants (`xO`)
give the rest of the kernel's parameters. Every input and the output must be aligned, and the output
must be dense across the outer dimensions (`so1 = S0 so`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32O
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell32 lo64 hi64)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. `S0`, `S1` are the outer
sizes; each tensor's row `q` starts at `ptr + 4 ((q mod S0) s0 + (q / S0) s1)`. The output is dense
across the outer dimensions (`so1 = S0 so`). -/
structure F32OLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  pS0 : MemRead.load L.param 36 .w32 = some (.int S0)
  pS1 : MemRead.load L.param 40 .w32 = some (.int S1)
  psa0 : MemRead.load L.param 44 .w32 = some (.int sa0)
  psa1 : MemRead.load L.param 48 .w32 = some (.int sa1)
  psb0 : MemRead.load L.param 52 .w32 = some (.int sb0)
  psb1 : MemRead.load L.param 56 .w32 = some (.int sb1)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  pso1 : MemRead.load L.param 64 .w32 = some (.int so1)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  S01 : 1 ≤ S0
  S02 : S0 < 2 ^ 31
  S10 : 0 ≤ S1
  S11 : S1 < 2 ^ 32
  sa00 : 0 ≤ sa0
  sa01 : sa0 < 2 ^ 31
  sa10 : 0 ≤ sa1
  sa11 : sa1 < 2 ^ 31
  sb00 : 0 ≤ sb0
  sb01 : sb0 < 2 ^ 31
  sb10 : 0 ≤ sb1
  sb11 : sb1 < 2 ^ 31
  so0 : 0 ≤ so
  so1' : so < 2 ^ 31
  so10 : 0 ≤ so1
  so11 : so1 < 2 ^ 31
  sa04 : sa0 % 4 = 0
  sa14 : sa1 % 4 = 0
  sb04 : sb0 % 4 = 0
  sb14 : sb1 % 4 = 0
  so4 : so % 4 = 0
  so1e : so1 = S0 * so
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  b16 : b % 16 = 0
  o16 : o % 16 = 0
  qa : (S0 - 1) * sa0 + ((T / W) / S0) * sa1 < 2 ^ 31
  qb : (S0 - 1) * sb0 + ((T / W) / S0) * sb1 < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((S0 - 1) * sb0 + ((T / W) / S0) * sb1) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((S0 - 1) * sb0 + ((T / W) / S0) * sb1) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

/-- Thread `(c, i)`'s row. -/
def rowq (W : ℤ) (c i : ℕ) : ℤ := (256 * (c : ℤ) + i) / W

/-- Thread `(c, i)`'s shape: its row starts as the input pointers, input strides 0. -/
def shapeO (a b o n W T S0 sa0 sa1 sb0 sb1 so : ℤ) (c i : ℕ) : Sh :=
  ⟨c, i, a + 4 * off S0 sa0 sa1 (rowq W c i), b + 4 * off S0 sb0 sb1 (rowq W c i), o, n, W, T, 0, 0, so⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

theorem F32OLaunch.loaded (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : (params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.so0
  have := (off_le hL.S01 hL.sa00 hL.sa10 le_rfl (Int.ediv_nonneg hL.T0 (by have := hL.W1; omega) : 0 ≤ T / W))
  have := (off_le hL.S01 hL.sb00 hL.sb10 le_rfl (Int.ediv_nonneg hL.T0 (by have := hL.W1; omega) : 0 ≤ T / W))
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  have hq := (divFacts ht0 hL.W1).1
  have hqQ := Int.ediv_le_ediv (by have := hL.W1; omega : 0 < W) ht.le
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1' hL.qo hL.oEnd hL.o16 hL.so4 rfl,
    off_row hL.a0 hL.S01 hL.sa00 hL.sa10 hL.sa04 hL.sa14 hq hqQ rfl rfl hL.qa hL.aEnd hL.a16,
    off_row hL.b0 hL.S01 hL.sb00 hL.sb10 hL.sb04 hL.sb14 hq hqQ rfl rfl hL.qb hL.bEnd hL.b16,
    hL.S01, hL.S02, hL.so1e, hL.sa00, hL.sa01, hL.sa10, hL.sa11, hL.sb00, hL.sb01, hL.sb10, hL.sb11, hL.so0, hL.so1', hL.so10, hL.so11⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {ut : SymTerm → SymTerm → SymTerm} (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel ut).Ok ((params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env c.val i.val) (gridEnvV L 256 c i) M₀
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
end Sol.F32O
