import Sol.T16SPaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.UsBTheorem
import Sol.T16Theorem
import Sol.HexCongr

/-!
# 16-bit three-input elementwise kernels with all inputs strided are correct for every shape

`ternss_b16_every_element`: the two-input strided 16-bit theorems
(`UsBBTheorem.lean`) with a third strided input, for the kernel the builder compiles when all three
inputs' strides along the row are neither 0 nor 1 (`row_steps = (None, None, None)`). Element `k` of row
`q` is read at `a + 2 q sa + 2 k ssa`, `b + 2 q sb + 2 k ssb` and `e + 2 q se + 2 k sse`. The stored value
is `ut` of the three input elements in a tail window, and `ht` of the six input elements behind each
32-bit store of a full window. A kernel instance supplies its body, `ut`, `ht` and the path checks
(`PathsOk`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16S
open IntEval
open Sol.AddSym (env0)
open Sol.UsB (cell16)
open Sol.T16 (TCongr)

section
variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa ssb sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa ssb sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb ∧
    StepOk r W sse

node_values (h : Facts cx tid q r Q a b e o n W T sa sb se so ssa ssb sse) in (params a b e o n W T p44 sa sb se so ssa ssb sse).env cx tid
end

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
  launch_loaded hL

theorem facts (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so ssa ssb sse := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm → SymTerm → SymTerm} {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm} (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜) :
    (kernel ut ht).Fits (params a b e o n W T p44 sa sb se so ssa ssb sse) L G M₀ o n W T so 2 16 := by
  launch_fits 8 hL [sepA, sepB, sepE]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}
  {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm}

/-- The spec for a 32-bit output cell of a full window: `ht` of the 16-bit input elements at byte
addresses `A₁`, `B₁`, `C₁` (the low half's operands) and `A₂`, `B₂`, `C₂` (the high half's). -/
def hexSpec (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm)
    (A₁ B₁ C₁ A₂ B₂ C₂ : ℤ) : SymTerm :=
  ht (cell16 (.const A₁)) (cell16 (.const B₁)) (cell16 (.const C₁)) (cell16 (.const A₂))
    (cell16 (.const B₂)) (cell16 (.const C₂))

/-- The spec for a 16-bit output element: `ut` of the input elements at byte addresses `A`, `B`, `C`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa ssb sse : ℤ}

variable (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hP hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged. -/
theorem unchanged (x : ℕ) (hx : (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x) :
    g_f.global.rd x = M₀.rd x :=
  (Split.cells hP.check (fits hL M₀) hdisj hle8 hfit regs hrun hfin).2.2 x hx

include hU hH in
/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbor, the cell being `ht`
of input elements `2 (k / 2)` and `2 (k / 2) + 1` of all three inputs (element `m` at
`a + 2 q sa + 2 m ssa`, `b + 2 q sb + 2 m ssb` and `e + 2 q se + 2 m sse`); in the tail window it is
the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of input element `k` of each. -/
theorem ternss_b16_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (hexSpec ht (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * sse))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ssa)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((k : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v):= by
  every_element 8 2 [hexSpec, tailSpec, hk] [hU, hH]

end

end Sol.T16S
#print axioms Sol.T16S.ternss_b16_every_element
