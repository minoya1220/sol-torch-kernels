import Sol.UsBPaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.UnSymTheorem
import Sol.ValueCongr

/-!
# 16-bit one-input elementwise kernels with a strided input are correct for every shape

`unops_b16_every_element`: the contiguous 16-bit one-input theorems
(`UnSymTheorem.lean`) for the kernel the builder compiles when the input's stride along the row is
neither 0 nor 1 (`row_steps = (None,)`). Element `k` of row `q` is read at `a + 2 q sa + 2 k ss`. The
stored value is `ut` of each 16-bit input element in a tail window, and `pt` of each pair of input
elements in a full window, whose 32-bit stores each hold two results. A kernel instance supplies its
body, `ut`, `pt` and the path checks (`PathsOk`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.UsB
open IntEval
open Sol.AddSym (env0 BCongr)
open Sol.UnSym (UCongr)

section
variable {cx tid q r Q a o n W T p28 sa so ss : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so ss : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ss)) 1 ∧ StepOk r W ss

node_values (h : Facts cx tid q r Q a o n W T sa so ss) in (params a o n W T p28 sa so ss).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure UsLaunch (L : Launch 𝕜) (G : ℕ) (a o n W T p28 sa so ss : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  po : MemRead.load L.param 8 .w64 = some (.int o)
  pn : MemRead.load L.param 16 .w32 = some (.int n)
  pW : MemRead.load L.param 20 .w32 = some (.int W)
  pT : MemRead.load L.param 24 .w32 = some (.int T)
  p6 : MemRead.load L.param 28 .w32 = some (.int p28)
  psa : MemRead.load L.param 32 .w32 = some (.int sa)
  pso : MemRead.load L.param 36 .w32 = some (.int so)
  pss : MemRead.load L.param 40 .w32 = some (.int ss)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p280 : 0 ≤ p28
  p281 : p28 < 2 ^ 32
  sa0 : 0 ≤ sa
  so0 : 0 ≤ so
  ss0 : 0 ≤ ss
  sa1 : sa < 2 ^ 31
  so1 : so < 2 ^ 31
  ss1 : ss < 2 ^ 31
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ss) + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ss) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a

def cell16 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w16) x

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

theorem UsLaunch.loaded (hL : UsLaunch L G a o n W T p28 sa so ss) : (params a o n W T p28 sa so ss).Loaded L G := by
  launch_loaded hL

theorem facts (hL : UsLaunch L G a o n W T p28 sa so ss) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a o n W T sa so ss := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm} {pt : SymTerm → SymTerm → SymTerm} (hL : UsLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜) :
    (kernel ut pt).Fits (params a o n W T p28 sa so ss) L G M₀ o n W T so 2 16 := by
  launch_fits 8 hL [sepA]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm} {pt : SymTerm → SymTerm → SymTerm}

/-- The spec for a 32-bit output cell of a full window: `pt` of the 16-bit input elements at byte
addresses `A₁` and `A₂` (the element at `A₁` goes in the low half). -/
def pkSpec (pt : SymTerm → SymTerm → SymTerm) (A₁ A₂ : ℤ) : SymTerm :=
  pt (cell16 (.const A₁)) (cell16 (.const A₂))

/-- The spec for a 16-bit output element: `ut` of the input element at byte address `A`. -/
def tailSpec (ut : SymTerm → SymTerm) (A : ℤ) : SymTerm := ut (cell16 (.const A))

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

variable (hP : PathsOk bd ut pt) (hU : UCongr 𝕜 ut) (hB : BCongr 𝕜 pt)
    (hL : UsLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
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

include hU hB in
/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being
`pt` of the input elements `2 (k / 2)` and `2 (k / 2) + 1` of the row (input element `m` at
`a + 2 q sa + 2 m ss`); in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of
input element `k`. -/
theorem unops_b16_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (pkSpec pt (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ss))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v):= by
  every_element 8 2 [pkSpec, tailSpec] [hU, hB]

end

end Sol.UsB
#print axioms Sol.UsB.unops_b16_every_element
