import Sol.F32SSPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32STheorem

/-!
# fp32 two-input elementwise kernels with both inputs strided are correct for every shape

`binss_f32_every_element`: the strided one-input theorems
(`F32STheorem.lean`) for the kernel the builder compiles when both inputs' strides along the row are
neither 0 nor 1 (`row_steps = (None, None)`). Element `k` of row `q` is read at `a + 4 q sa + 4 k ssa`
and `b + 4 q sb + 4 k ssb`. A kernel instance supplies its body, `bt` and the path checks
(`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32SS
open IntEval
open Sol.F32 (cell32 env0 BCongr)

section
variable {cx tid q r Q a b o n W T p36 sa sb so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb

node_values (h : Facts cx tid q r Q a b o n W T sa sb so ssa ssb) in (params a b o n W T p36 sa sb so ssa ssb).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32SSLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssa ssb : ℤ) : Prop where
  loaded : (params a b o n W T p36 sa sb so ssa ssb).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 4) (stride := sa) (align := 1) (Q := T / W) (span := 16 * (W * ssa))
  rowsB : Rows b (elem := 4) (stride := sb) (align := 1) (Q := T / W) (span := 16 * (W * ssb))
  rowsO : Rows o (elem := 4) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  stepA : 0 ≤ ssa ∧ ssa < 2 ^ 31
  stepB : 0 ≤ ssb ∧ ssb < 2 ^ 31
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * (W * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * (W * ssb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

theorem facts (hL : F32SSLaunch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so ssa ssb := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {bt : SymTerm → SymTerm → SymTerm} (hL : F32SSLaunch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜) :
    (kernel bt).Fits (params a b o n W T p36 sa sb so ssa ssb) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA, sepB]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt : SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

/-- The spec for an output element: `bt` of the 32-bit input elements at byte addresses `A` and `B`. -/
def spec (bt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := bt (cell32 (.const A)) (cell32 (.const B))

variable (hP : PathsOk bd bt) (hB : BCongr 𝕜 bt)
    (hL : F32SSLaunch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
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

include hB in
/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to `bt` of the 32-bit input elements at `a + 4 q sa + 4 k ssa` and
`b + 4 q sb + 4 k ssb`. -/
theorem binss_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec bt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v:= by
  every_element 4 1 [spec] [hB]

end

end Sol.F32SS
#print axioms Sol.F32SS.binss_f32_every_element
