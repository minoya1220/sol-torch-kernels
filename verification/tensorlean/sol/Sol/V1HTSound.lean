import Sol.V1HTEval
import Sol.AddSymSound
import Sol.F32TSound
import Sol.AddSymTheorem
import Sol.F32TTheorem
import Sol.GridCore

/-! # Per-thread soundness for the vector-width-1 16-bit three-input kernel, symbolic shapes

Each thread with a row (`t < T`) and an element in it (`r < n`) reads the three inputs' elements at
`A + 2 r`, `B + 2 r` and `C + 2 r` and writes one 16-bit element at `P + 2 r`. A thread's shape
`S : Sh3` gives the 16-bit two-input shapes `S.abH` and `S.acH`, so the two-input lemmas apply. In Lean the
third input's pointer and stride are `e` and `se`, which keeps `c` for the CTA index. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1HT
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell16)
open Sol.F32T (Sh3 Sh3.abH Sh3.acH Sh3.CH)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The 16-bit two-input shape with inputs `a` and `b`. -/
def _root_.Sol.F32T.Sh3.abH (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.b, S.o, S.n, S.W, S.T, S.sa, S.sb, S.so⟩

/-- The 16-bit two-input shape with inputs `a` and `c`. -/
def _root_.Sol.F32T.Sh3.acH (S : Sh3) : Sh := ⟨S.cx, S.tid, S.a, S.c, S.o, S.n, S.W, S.T, S.sa, S.sc, S.so⟩

/-- The start of the third input's row, 16-bit elements. -/
def _root_.Sol.F32T.Sh3.CH (S : Sh3) : ℤ := S.acH.B

/-- The launch: parameter values and preconditions. Shapes are variables. Only the output must be
aligned, to its 4-byte elements. -/
structure V1HTLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so : ℤ) : Prop where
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
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  se1 : se < 2 ^ 31
  so1 : so < 2 ^ 31
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  o2 : o % 2 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * W + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * W + 64 < 2 ^ 62
  eEnd : e + 2 * ((T / W) * se) + 2 * W + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 2 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ b
  sepE : e + 2 * ((T / W) * se) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ e

def shape (a b e o n W T sa sb se so : ℤ) (c i : ℕ) : Sh3 := ⟨c, i, a, b, e, o, n, W, T, sa, sb, se, so⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem V1HTLaunch.loaded (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) : (params a b e o n W T p44 sa sb se so).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.sa0; have := qle hL.W1 hL.T0 hL.sb0; have := qle hL.W1 hL.T0 hL.se0
  have := qle hL.W1 hL.T0 hL.so0
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o2 (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.a0 hL.sa0 hL.sa1 hL.qa hL.aEnd (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.b0 hL.sb0 hL.sb1 hL.qb hL.bEnd (Int.emod_one _) (Int.emod_one _) rfl,
    .of hL.W1 ht0 ht hL.e0 hL.se0 hL.se1 hL.qe hL.eEnd (Int.emod_one _) (Int.emod_one _) rfl⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok {u : SymTerm → SymTerm → SymTerm → SymTerm} (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (c.val : ℤ) + i.val < T) :
    (kernel u).Ok ((params a b e o n W T p44 sa sb se so).env c.val i.val) (gridEnvV L 256 c i) M₀
      (o + 2 * ((256 * (c.val : ℤ) + i.val) / W * so)) ((256 * (c.val : ℤ) + i.val) % W) n o
      (o + 2 * (T / W * so) + 2 * W) 2 := by
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
  have sepA := hL.sepA; have sepB := hL.sepB; have sepE := hL.sepE
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  split_ok 1 henv h

end
end Sol.V1HT
