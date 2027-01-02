import Sol.F32S3LPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32STheorem
import Sol.F32TTheorem

/-!
# fp32 three-input elementwise kernels with all inputs strided are correct for every shape (two value functions)

A copy of `F32S3Theorem.lean` whose kernels store `vt` in full windows and `bt` in the tail, for
kernels such as lerp that compute the two differently.

`ternss_f32_every_element`: the strided one-input theorems
(`F32STheorem.lean`) for the kernel the builder compiles when all three inputs' strides along the row
are neither 0 nor 1 (`row_steps = (None, None, None)`). Element `k` of row `q` is read at
`a + 4 q sa + 4 k ssa`, `b + 4 q sb + 4 k ssb` and `d + 4 q sd + 4 k ssd`. A kernel instance supplies
its body, `bt`, `vt` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32S3L
open IntEval
open Sol.F32 (cell32 env0)
open Sol.F32T (TCongr)

section
variable {cx tid q r Q a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b d o n W T sa sb sd so ssa ssb ssd : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * (W * ssb)) 1 ∧ RowOk d 4 q Q sd (16 * (W * ssd)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb ∧
    StepOk r W ssd

node_values (h : Facts cx tid q r Q a b d o n W T sa sb sd so ssa ssb ssd) in (params a b d o n W T p44 sa sb sd so ssa ssb ssd).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32S3Launch (L : Launch 𝕜) (G : ℕ) (a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ) : Prop where
  loaded : (params a b d o n W T p44 sa sb sd so ssa ssb ssd).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 4) (stride := sa) (align := 1) (Q := T / W) (span := 16 * (W * ssa))
  rowsB : Rows b (elem := 4) (stride := sb) (align := 1) (Q := T / W) (span := 16 * (W * ssb))
  rowsC : Rows d (elem := 4) (stride := sd) (align := 1) (Q := T / W) (span := 16 * (W * ssd))
  rowsO : Rows o (elem := 4) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  stepA : 0 ≤ ssa ∧ ssa < 2 ^ 31
  stepB : 0 ≤ ssb ∧ ssb < 2 ^ 31
  stepC : 0 ≤ ssd ∧ ssd < 2 ^ 31
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * (W * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * (W * ssb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepC : d + 4 * ((T / W) * sd) + 16 * (W * ssd) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ d

section
variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

theorem facts (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b d o n W T sa sb sd so ssa ssb ssd := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {bt vt : SymTerm → SymTerm → SymTerm → SymTerm} (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜) :
    (kernel bt vt).Fits (params a b d o n W T p44 sa sb sd so ssa ssb ssd) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA, sepB, sepC]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt vt : SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

/-- The spec for an output element: `tt` of the 32-bit input elements at byte addresses `A`, `B` and `D`. -/
def spec (tt : SymTerm → SymTerm → SymTerm → SymTerm) (A B D : ℤ) : SymTerm :=
  tt (cell32 (.const A)) (cell32 (.const B)) (cell32 (.const D))

variable (hP : PathsOk bd bt vt) (hTb : TCongr 𝕜 bt) (hTv : TCongr 𝕜 vt)
    (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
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

include hTb hTv in
/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to `vt` (full window) or `bt` (tail window) of the 32-bit input elements at `a + 4 q sa + 4 k ssa`,
`b + 4 q sb + 4 k ssb` and `d + 4 q sd + 4 k ssd`. -/
theorem ternss_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec vt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))
          (d + 4 * ((q : ℤ) * sd) + 4 * ((k : ℤ) * ssd))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec bt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))
          (d + 4 * ((q : ℤ) * sd) + 4 * ((k : ℤ) * ssd))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v):= by
  every_element 4 1 [spec] [hTb, hTv]

end

end Sol.F32S3L
#print axioms Sol.F32S3L.ternss_f32_every_element
