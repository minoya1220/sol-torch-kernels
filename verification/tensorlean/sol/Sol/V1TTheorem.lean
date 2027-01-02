import Sol.V1TPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32TTheorem

/-!
# The vector-width-1 fp32 three-input kernels are correct for every shape

`v1t_f32_every_element`: for any grid size, row count, row length, window count,
pointers and row strides that satisfy `V1TLaunch`, every finished run of a kernel whose paths match
the records (`PathsOk bd u`) leaves each output element equal to `u` of the matching input elements,
and memory away from the output unchanged. This is the kernel the builder launches when the row has
one element; the theorem covers any row length up to the window count.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1T
open IntEval
open Sol.F32 (cell32 env0)
open Sol.F32T (TCongr)

section
variable {cx tid q r Q a b e o n W T p44 sa sb se so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (4 * W) 4 ∧ RowOk a 4 q Q sa (4 * W) 1 ∧ RowOk b 4 q Q sb (4 * W) 1 ∧
    RowOk e 4 q Q se (4 * W) 1

node_values (h : Facts cx tid q r Q a b e o n W T sa sb se so) in (params a b e o n W T p44 sa sb se so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. Only the output must be
aligned, to its 4-byte elements. -/
structure V1TLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so : ℤ) : Prop where
  loaded : (params a b e o n W T p44 sa sb se so).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 4) (stride := sa) (align := 1) (Q := T / W) (span := 4 * W)
  rowsB : Rows b (elem := 4) (stride := sb) (align := 1) (Q := T / W) (span := 4 * W)
  rowsE : Rows e (elem := 4) (stride := se) (align := 1) (Q := T / W) (span := 4 * W)
  rowsO : Rows o (elem := 4) (stride := so) (align := 4) (Q := T / W) (span := 4 * W)
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 4 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 4 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 4 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 4 * W + 8 ≤ b
  sepE : e + 4 * ((T / W) * se) + 4 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 4 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem facts (hL : V1TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {u : SymTerm → SymTerm → SymTerm → SymTerm} (hL : V1TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) :
    (kernel u).Fits (params a b e o n W T p44 sa sb se so) L G M₀ o n W T so 4 4 := by
  launch_fits 1 hL [sepA, sepB, sepE]

end

variable {bd : Stmt} {u : SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

/-- The spec for an output element: `u` of the 32-bit input elements at byte addresses `A` (of `a`),
`B` (of `b`) and `C` (of `e`). -/
def spec (u : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  u (cell32 (.const A)) (cell32 (.const B)) (cell32 (.const C))

variable (hP : PathsOk bd u) (hU : TCongr 𝕜 u)
    (hL : V1TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hP hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged. -/
theorem unchanged (x : ℕ) (hx : (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 4 * W + 8 ≤ x) :
    g_f.global.rd x = M₀.rd x :=
  (Split.cells hP.check (fits hL M₀) hdisj hle8 hfit regs hrun hfin).2.2 x hx

include hU in
/-- **Every element of every row.** With `R` rows of `n ≤ W` elements, `T = R W` working threads
and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to `u` of the input elements at the same offsets. -/
theorem v1t_f32_every_element (R : ℕ) (hT : T = R * W) (hnW : n ≤ W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ w, (spec u (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))
          (e + 4 * ((q : ℤ) * se) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some w → Val.Agree .w32 w v:= by
  only_element [spec] [hU]

end

end Sol.V1T
#print axioms Sol.V1T.v1t_f32_every_element
