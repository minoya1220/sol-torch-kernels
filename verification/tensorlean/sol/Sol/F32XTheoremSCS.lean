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
  pssa : MemRead.load L.param 64 .w32 = some (.int ssa)
  psse : MemRead.load L.param 68 .w32 = some (.int sse)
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
  sa1 : sa < 2 ^ 31
  sb0 : 0 ≤ sb
  sb1 : sb < 2 ^ 31
  se0 : 0 ≤ se
  se1 : se < 2 ^ 31
  so0 : 0 ≤ so
  so1 : so < 2 ^ 31
  so4 : so % 4 = 0
  ssa0 : 0 ≤ ssa
  ssa1 : ssa < 2 ^ 31
  sse0 : 0 ≤ sse
  sse1 : sse < 2 ^ 31
  sb4 : sb % 4 = 0
  b16 : b % 16 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 16 * W + 64 < 2 ^ 62
  eEnd : e + 4 * ((T / W) * se) + 4 * ((4 * W) * sse) + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepE : e + 4 * ((T / W) * se) + 4 * ((4 * W) * sse) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa sse : ℤ}

theorem F32XLaunch.loaded (hL : F32XLaunch L G a b e o n W T p44 sa sb se so ssa sse) : (params a b e o n W T p44 sa sb se so ssa sse).Loaded L G := by
  launch_loaded hL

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
