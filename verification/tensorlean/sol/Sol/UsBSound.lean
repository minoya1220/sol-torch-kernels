import Sol.UsBEval
import Sol.AddSymSound
import Sol.AddSymTheorem
import Sol.UnSymTheorem
import Sol.GridCore

/-! # Per-thread soundness for the 16-bit one-input kernel with a strided input, symbolic shapes

The contiguous 16-bit one-input proof (`UnSymSound.lean`) with each read at its own strided address.
Shapes are `AddSym.Sh` with the output in every pointer field; the input's pointer `a`, row stride `sa`
and element step `ss` are launch constants (`UsBEval.lean`). Only the output must be aligned. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.UsB
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P shape)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0).specs

/-- The start of the thread's input row. -/
def Sh.AS (s : Sh) (a sa : ℤ) : ℤ := a + 2 * (s.q * sa)

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure UsLaunch (L : Launch 𝕜) (G : ℕ) (a o n W T p28 sa so ss : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  po : MemRead.load L.param 8 .w64 = some (.int o)
  pn : MemRead.load L.param 16 .w32 = some (.int n)
  pW : MemRead.load L.param 20 .w32 = some (.int W)
  pT : MemRead.load L.param 24 .w32 = some (.int T)
  p6 : MemRead.load L.param 28 .w32 = some (.int p28)
  psa : MemRead.load L.param 32 .w32 = some (.int sa)
  pso : MemRead.load L.param 36 .w32 = some (.int so)
  pss : MemRead.load L.param 40 .w32 = some (.int ss)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p280 : 0 ≤ p28
  p281 : p28 < 2 ^ 32
  sa0 : 0 ≤ sa
  so0 : 0 ≤ so
  ss0 : 0 ≤ ss
  sa1 : sa < 2 ^ 31
  so1 : so < 2 ^ 31
  ss1 : ss < 2 ^ 31
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ss) + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ss) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a

def cell16 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w16) x

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

theorem UsLaunch.loaded (hL : UsLaunch L G a o n W T p28 sa so ss) : (params a o n W T p28 sa so ss).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.so0
  have := mul_nonneg (by have := hL.W1; omega : 0 ≤ W) hL.ss0
  have aEnd := hL.aEnd; simp only [mul_assoc] at aEnd
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : UsLaunch L G a o n W T p28 sa so ss) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a o n W T sa so ss := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o16 hL.so8 rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa (by linear_combination hL.aEnd) (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 hL.ss0 hL.ss1⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {ut : SymTerm → SymTerm} {pt : SymTerm → SymTerm → SymTerm} (hL : UsLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel ut pt).Ok ((params a o n W T p28 sa so ss).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 2 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 2 * (T / W * so) + 16 * W) 16 := by
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
  have sepA := hL.sepA
  try simp only [mul_assoc] at sepA
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 8 henv h

end
end Sol.UsB
