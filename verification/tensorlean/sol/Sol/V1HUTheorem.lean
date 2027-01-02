import Sol.V1HUPaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.UnSymTheorem

/-!
# The vector-width-1 16-bit one-input kernels are correct for every shape

`v1u_b16_every_element`: for any grid size, row count, row length, window count,
pointers and row strides that satisfy `V1Launch`, every finished run of a kernel whose paths match
the records (`PathsOk bd u`) leaves each output element equal to `u` of the matching input element,
and memory away from the output unchanged. This is the kernel the builder launches when the row has
one element; the theorem covers any row length up to the window count.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1HU
open IntEval
open Sol.AddSym (cell16 env0)
open Sol.UnSym (UCongr)

section
variable {cx tid q r Q a o n W T p28 sa so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (2 * W) 2 ∧ RowOk a 2 q Q sa (2 * W) 1

node_values (h : Facts cx tid q r Q a o n W T sa so) in (params a o n W T p28 sa so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. Only the output must be
aligned, to its 2-byte elements. -/
structure V1HULaunch (L : Launch 𝕜) (G : ℕ) (a o n W T p28 sa so : ℤ) : Prop where
  loaded : (params a o n W T p28 sa so).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 2) (stride := sa) (align := 1) (Q := T / W) (span := 2 * W)
  rowsO : Rows o (elem := 2) (stride := so) (align := 2) (Q := T / W) (span := 2 * W)
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ a

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so : ℤ}

theorem facts (hL : V1HULaunch L G a o n W T p28 sa so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a o n W T sa so := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {u : SymTerm → SymTerm} (hL : V1HULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜) :
    (kernel u).Fits (params a o n W T p28 sa so) L G M₀ o n W T so 2 2 := by
  launch_fits 1 hL [sepA]

end

variable {bd : Stmt} {u : SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so : ℤ}

/-- The spec for an output element: `u` of the 16-bit input element at byte address `A`. -/
def spec (u : SymTerm → SymTerm) (A : ℤ) : SymTerm := u (cell16 (.const A))

variable (hP : PathsOk bd u) (hU : UCongr 𝕜 u)
    (hL : V1HULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hP hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged. -/
theorem unchanged (x : ℕ) (hx : (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ x) :
    g_f.global.rd x = M₀.rd x :=
  (Split.cells hP.check (fits hL M₀) hdisj hle8 hfit regs hrun hfin).2.2 x hx

include hU in
/-- **Every element of every row.** With `R` rows of `n ≤ W` elements, `T = R W` working threads
and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 16-bit output cell
`o + 4 q so + 4 k`, equal to `u` of the input element at the same offset. -/
theorem v1u_b16_every_element (R : ℕ) (hT : T = R * W) (hnW : n ≤ W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ w, (spec u (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some w → Val.Agree .w16 w v:= by
  only_element [spec] [hU]

end

end Sol.V1HU
#print axioms Sol.V1HU.v1u_b16_every_element
