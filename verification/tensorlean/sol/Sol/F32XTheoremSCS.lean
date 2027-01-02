import Sol.F32XPathsSCS
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32STheorem
import Sol.F32TTheorem

/-!
# fp32 three-input elementwise kernels with mixed strides (input 1 strided, input 2 contiguous, input 3 strided)

`ternx_f32_every_element`: the kernel the builder compiles for these row steps. A
contiguous input's element `k` of row `q` is read at `p + 4 q sp + 4 k`, a strided input's at `p + 4 q sp + 4 k
ssp`. In a full window the kernel stores `vt` of the three elements (a contiguous input read as halves of 64-bit
words); in a tail window it stores `bt`. A kernel instance supplies its body, `bt`, `vt` and the path checks
(`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32XSCS
open IntEval
open Sol.F32 (cell32 env0 elem64 lo64 hi64)
open Sol.F32T (TCongr)

section
variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * W) 16 ∧ RowOk e 4 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssa ∧ StepOk r W sse

node_values (h : Facts cx tid q r Q a b e o n W T sa sb se so ssa sse) in (params a b e o n W T p44 sa sb se so ssa sse).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32XLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so ssa sse : ℤ) : Prop where
  loaded : (params a b e o n W T p44 sa sb se so ssa sse).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 4) (stride := sa) (align := 1) (Q := T / W) (span := 16 * (W * ssa))
  rowsB : Rows b (elem := 4) (stride := sb) (align := 16) (Q := T / W) (span := 16 * W)
  rowsE : Rows e (elem := 4) (stride := se) (align := 1) (Q := T / W) (span := 16 * (W * sse))
  rowsO : Rows o (elem := 4) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  stepA : 0 ≤ ssa ∧ ssa < 2 ^ 31
  stepE : 0 ≤ sse ∧ sse < 2 ^ 31
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * (W * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepE : e + 4 * ((T / W) * se) + 16 * (W * sse) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa sse : ℤ}

theorem facts (hL : F32XLaunch L G a b e o n W T p44 sa sb se so ssa sse) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so ssa sse := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {bt vt : SymTerm → SymTerm → SymTerm → SymTerm} (hL : F32XLaunch L G a b e o n W T p44 sa sb se so ssa sse) (M₀ : Mem 𝕜) :
    (kernel bt vt).Fits (params a b e o n W T p44 sa sb se so ssa sse) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA, sepB, sepE]

end

variable {bd : Stmt} {bt vt : SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa sse : ℤ}

/-- The spec for an output element in a full window: `vt` of the three inputs' elements at byte
addresses `A`, `B`, `C` (a contiguous input's element read as a half of a 64-bit word). -/
def vecSpec (vt : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  vt (cell32 (.const A)) (elem64 B) (cell32 (.const C))

/-- The spec for an output element in a tail window: `bt` of the 32-bit input elements at `A`, `B`, `C`. -/
def tailSpec (bt : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  bt (cell32 (.const A)) (cell32 (.const B)) (cell32 (.const C))

variable (hP : PathsOk bd bt vt) (hB : TCongr 𝕜 bt) (hV : TCongr 𝕜 vt)
    (hL : F32XLaunch L G a b e o n W T p44 sa sb se so ssa sse) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hP hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged. -/
theorem unchanged (x : ℕ) (hx : (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x) :
    g_f.global.rd x = M₀.rd x :=
  (Split.cells hP.check (fits hL M₀) hdisj hle8 hfit regs hrun hfin).2.2 x hx

include hB hV in
/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`: in a full window equal to `vt` of the three inputs' elements `k` (a contiguous input's
at `p + 4 q sp + 4 k`, as a half of a 64-bit word, a strided input's at `p + 4 q sp + 4 k ssp`), in a tail
window equal to `bt` of the same elements. -/
theorem ternx_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ)) (e + 4 * ((q : ℤ) * se) + 4 * ((k : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec bt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ)) (e + 4 * ((q : ℤ) * se) + 4 * ((k : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v):= by
  every_element 4 1 [vecSpec, tailSpec, F32.elem64] [hB, hV]

end

end Sol.F32XSCS
#print axioms Sol.F32XSCS.ternx_f32_every_element
