import Sol.V1HTPaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.F32TTheorem

/-!
# The vector-width-1 16-bit three-input kernels are correct for every shape

`v1t_b16_every_element`: for any grid size, row count, row length, window count,
pointers and row strides that satisfy `V1HTLaunch`, every finished run of a kernel whose paths match
the records (`PathsOk bd u`) leaves each output element equal to `u` of the matching input elements,
and memory away from the output unchanged. This is the kernel the builder launches when the row has
one element; the theorem covers any row length up to the window count.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1HT
open IntEval
open Sol.AddSym (cell16 env0)
open Sol.F32T (TCongr)

section
variable {cx tid q r Q a b e o n W T p44 sa sb se so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (2 * W) 2 ∧ RowOk a 2 q Q sa (2 * W) 1 ∧ RowOk b 2 q Q sb (2 * W) 1 ∧
    RowOk e 2 q Q se (2 * W) 1

node_values (h : Facts cx tid q r Q a b e o n W T sa sb se so) in (params a b e o n W T p44 sa sb se so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. Only the output must be
aligned, to its 4-byte elements. -/
structure V1HTLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so : ℤ) : Prop where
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
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  se1 : se < 2 ^ 31
  so1 : so < 2 ^ 31
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  o2 : o % 2 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * W + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * W + 64 < 2 ^ 62
  eEnd : e + 2 * ((T / W) * se) + 2 * W + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 2 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ b
  sepE : e + 2 * ((T / W) * se) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem V1HTLaunch.loaded (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) : (params a b e o n W T p44 sa sb se so).Loaded L G := by
  launch_loaded hL

theorem facts (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b e o n W T sa sb se so := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {u : SymTerm → SymTerm → SymTerm → SymTerm} (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) :
    (kernel u).Fits (params a b e o n W T p44 sa sb se so) L G M₀ o n W T so 2 2 := by
  launch_fits 1 hL [sepA, sepB, sepE]

end

variable {bd : Stmt} {u : SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

/-- The spec for an output element: `u` of the 16-bit input elements at byte addresses `A` (of `a`),
`B` (of `b`) and `C` (of `e`). -/
def spec (u : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  u (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

variable (hP : PathsOk bd u) (hU : TCongr 𝕜 u)
    (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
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
`o + 2 q so + 2 k`, equal to `u` of the input elements at the same offsets. -/
theorem v1t_b16_every_element (R : ℕ) (hT : T = R * W) (hnW : n ≤ W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ w, (spec u (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * (k : ℤ))
          (e + 2 * ((q : ℤ) * se) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some w → Val.Agree .w16 w v:= by
  only_element [spec] [hU]

end

end Sol.V1HT
#print axioms Sol.V1HT.v1t_b16_every_element
