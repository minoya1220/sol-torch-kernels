import Sol.T16XPathsCSS
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.UsBTheorem
import Sol.T16Theorem
import Sol.HexCongr

/-!
# bf16 and fp16 three-input elementwise kernels with mixed strides (input 1 contiguous, input 2 strided, input 3 strided)

`ternx_b16_every_element`: the kernel the builder compiles for these row steps (vector
width 8). A contiguous input's element `k` of row `q` is read at `p + 2 q sp + 2 k`, a strided input's at `p + 2
q sp + 2 k ssp`. In a full window the kernel reads each contiguous input as 32-bit cells (two elements each) and
stores, in each 32-bit output cell, `ht` of the six operands behind it (a strided input's two elements, a
contiguous input's cell in both of its places); in a tail window it stores `ut` of the three 16-bit input
elements. A kernel instance supplies its body, `ut`, `ht` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16XCSS
open IntEval
open Sol.AddSym (cell32 env0)
open Sol.UsB (cell16)
open Sol.T16 (TCongr)
open Sol.T16S (HCongr)

section
variable {cx tid q r Q a b e o n W T p44 sa sb se so ssb sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssb sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssb ∧ StepOk r W sse

node_values (h : Facts cx tid q r Q a b e o n W T sa sb se so ssb sse) in (params a b e o n W T p44 sa sb se so ssb sse).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure T16XLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so ssb sse : ℤ) : Prop where
  loaded : (params a b e o n W T p44 sa sb se so ssb sse).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 2) (stride := sa) (align := 16) (Q := T / W) (span := 16 * W)
  rowsB : Rows b (elem := 2) (stride := sb) (align := 1) (Q := T / W) (span := 16 * (W * ssb))
  rowsE : Rows e (elem := 2) (stride := se) (align := 1) (Q := T / W) (span := 16 * (W * sse))
  rowsO : Rows o (elem := 2) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  stepB : 0 ≤ ssb ∧ ssb < 2 ^ 31
  stepE : 0 ≤ sse ∧ sse < 2 ^ 31
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 16 * (W * ssb) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepE : e + 2 * ((T / W) * se) + 16 * (W * sse) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssb sse : ℤ}

theorem facts (hL : T16XLaunch L G a b e o n W T p44 sa sb se so ssb sse) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so ssb sse := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm → SymTerm → SymTerm} {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm} (hL : T16XLaunch L G a b e o n W T p44 sa sb se so ssb sse) (M₀ : Mem 𝕜) :
    (kernel ut ht).Fits (params a b e o n W T p44 sa sb se so ssb sse) L G M₀ o n W T so 2 16 := by
  launch_fits 8 hL [sepA, sepB, sepE]

end

variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}
  {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssb sse : ℤ}

/-- The spec for a 32-bit output cell in a full window: `ht` of its six operands, a contiguous input's
32-bit cell at byte address `A` (in both of its places) and a strided input's two 16-bit elements at
`A₀` and `A₁`. -/
def vecSpec (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) (A B₀ B₁ C₀ C₁ : ℤ) : SymTerm :=
  ht (cell32 (.const A)) (cell16 (.const B₀)) (cell16 (.const C₀)) (cell32 (.const A)) (cell16 (.const B₁)) (cell16 (.const C₁))

/-- The spec for a 16-bit output element in a tail window: `ut` of the input elements at `A`, `B`, `C`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

variable (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16XLaunch L G a b e o n W T p44 sa sb se so ssb sse) (M₀ : Mem 𝕜)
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
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it sits
in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being `ht` of the
operands behind it (a contiguous input's 32-bit cell at `p + 2 q sp + 4 (k / 2)`, a strided input's
elements `2 (k / 2)` and `2 (k / 2) + 1`, element `m` at `p + 2 q sp + 2 m ssp`); in the tail window it
is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of the three inputs' elements `k` (a contiguous
input's at `p + 2 q sp + 2 k`). -/
theorem ternx_b16_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ht (a + 2 * ((q : ℤ) * sa) + 4 * ((k / 2 : ℕ) : ℤ))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * sse))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb)) (e + 2 * ((q : ℤ) * se) + 2 * ((k : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v):= by
  every_element 8 2 [vecSpec, tailSpec] [hU, hH]

end

end Sol.T16XCSS
#print axioms Sol.T16XCSS.ternx_b16_every_element
