import Sol.F32UPaths
import Sol.GridCore
import Sol.F32Theorem

/-!
# fp32 one-input elementwise kernels are correct for every shape meeting the launch preconditions

`unop_f32_every_element`: the two-input theorems (`F32Theorem.lean`) for a
kernel with one input, whose stored values are `ut` of each input element. A kernel instance supplies
its body, `ut` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32U
open IntEval
open Sol.F32 (cell32 lo64 hi64 env0 elem64)

section
variable {cx tid q r Q a o n W T p28 sa so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * W) 16

node_values (h : Facts cx tid q r Q a o n W T sa so) in (params a o n W T p28 sa so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32ULaunch (L : Launch 𝕜) (G : ℕ) (a o n W T p28 sa so : ℤ) : Prop where
  loaded : (params a o n W T p28 sa so).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 4) (stride := sa) (align := 16) (Q := T / W) (span := 16 * W)
  rowsO : Rows o (elem := 4) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so : ℤ}

theorem facts (hL : F32ULaunch L G a o n W T p28 sa so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a o n W T sa so := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm} (hL : F32ULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜) :
    (kernel ut).Fits (params a o n W T p28 sa so) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm}

/-- `u`'s value depends only on its operand's value, not on the launch's variables. -/
def UCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y : SymTerm),
    x.evalVal env M = y.evalVal env' M → (u x).evalVal env M = (u y).evalVal env' M

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so : ℤ}

/-- The spec for an output element in a full window: `ut` of the input element at byte address `A`,
read as a half of the 64-bit word that holds it. -/
def vecSpec (ut : SymTerm → SymTerm) (A : ℤ) : SymTerm := ut (elem64 A)

/-- The spec for an output element in a tail window: `ut` of the 32-bit input element at `A`. -/
def tailSpec (ut : SymTerm → SymTerm) (A : ℤ) : SymTerm := ut (cell32 (.const A))

variable (hP : PathsOk bd ut) (hU : UCongr 𝕜 ut)
    (hL : F32ULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜)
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

include hU in
/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to the spec on the input element at the same offset: read as a half of a
64-bit word in a full window, as a 32-bit cell in the tail window. -/
theorem unop_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v):= by
  every_element 4 1 [vecSpec, tailSpec, F32.elem64] [hU]

end

end Sol.F32U
#print axioms Sol.F32U.unop_f32_every_element
