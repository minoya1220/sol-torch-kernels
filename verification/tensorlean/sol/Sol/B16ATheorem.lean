import Sol.B16APaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.B16BTheorem

/-!
# 16-bit two-input kernels with a broadcast FIRST input are correct for every shape

`bcastA_b16_every_element`: `B16BTheorem.lean`'s theorems for a bf16 or fp16
kernel whose FIRST input has row stride 0, so each row reads one 16-bit element of it. In `B16ALaunch`
and in these statements, `a`, `sa` (and `A`) name the vector input, which is the kernel's second
argument (parameters 8 and 44), and `b`, `sb` (and `bS`) the broadcast input, its first argument
(parameters 0 and 40). `vf j` and `ut` take the vector input's data first and the broadcast element
second. A kernel instance supplies its body, `ut` (tail windows), `vf` (one function per 32-bit output
cell of the vector path) and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.B16A
open IntEval
open Sol.AddSym (cell32 cell16 BCongr env0)

section
variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * W) 1

node_values (h : Facts cx tid q r Q a b o n W T sa sb so) in (params a b o n W T p36 sa sb so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure B16ALaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so : ℤ) : Prop where
  loaded : (params a b o n W T p36 sa sb so).Loaded L G
  sizes : Sizes n W T
  rowsA : Rows a (elem := 2) (stride := sa) (align := 16) (Q := T / W) (span := 16 * W)
  rowsB : Rows b (elem := 2) (stride := sb) (align := 1) (Q := T / W) (span := 16 * W)
  rowsO : Rows o (elem := 2) (stride := so) (align := 16) (Q := T / W) (span := 16 * W)
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

theorem facts (hL : B16ALaunch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm → SymTerm} {vf : Nat → SymTerm → SymTerm → SymTerm} (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜) :
    (kernel ut vf).Fits (params a b o n W T p36 sa sb so) L G M₀ o n W T so 2 16 := by
  launch_fits 8 hL [sepA, sepB]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm} {vf : Nat → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

/-- The spec for 32-bit output cell `j` of a full window: `vf j` of the vector input's 32-bit cell at
byte address `A` and the broadcast 16-bit element at `B`. -/
def vecSpec (vf : Nat → SymTerm → SymTerm → SymTerm) (j : Nat) (A B : ℤ) : SymTerm :=
  vf j (cell32 (.const A)) (cell16 (.const B))

/-- The spec for a 16-bit output element: `ut` of the input elements at `A` and `B`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (cell16 (.const A)) (cell16 (.const B))

variable (hP : PathsOk bd ut vf) (hU : BCongr 𝕜 ut) (hV : ∀ j, BCongr 𝕜 (vf j))
    (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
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

include hU hV in
/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour and equal to
`vf ((k % 8) / 2)` of the vector input's cell at the same offset and the row's broadcast element at
`b + 2 q sb`; in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of the vector
input's element at the same offset and that broadcast element. -/
theorem bcastA_b16_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vf ((k % 8) / 2) (a + 2 * ((q : ℤ) * sa) + 4 * (k / 2 : ℕ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v):= by
  every_element 8 2 [vecSpec, tailSpec] [hU, hV]

end

end Sol.B16A
#print axioms Sol.B16A.bcastA_b16_every_element
