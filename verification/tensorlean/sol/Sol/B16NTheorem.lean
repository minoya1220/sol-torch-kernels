import Sol.B16NPaths
import Sol.GridCore
import Sol.AddSymTheorem
import Sol.UsBTheorem
import Sol.ValueCongr

/-!
# 16-bit two-input elementwise kernels with a strided first input and a contiguous second input

`binn_b16_every_element`: the kernel the builder compiles when the first input's
stride along the row is neither 0 nor 1 and the second input is contiguous (`row_steps = (None, 1)`). It
is the `B16M` kernel with the inputs' parameters exchanged, and the statements are `B16M`'s with the
same names: `a`, `sa` are the CONTIGUOUS input's pointer and row stride (the second torch input,
parameters 8 and 44) and `b`, `sb`, `ssb` the STRIDED input's (the first torch input, parameters 0, 40
and 52). So in `vt c y z` the cell `c` is the second torch input's and `y`, `z` the first torch input's
elements, and in `bt x y` the first argument is the second torch input's element. A kernel instance
supplies its body, `bt`, `vt` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.B16N
open IntEval
open Sol.AddSym (cell32 env0 BCongr)
open Sol.UsB (cell16)

section
variable {cx tid q r Q a b o n W T p36 sa sb so ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssb

node_values (h : Facts cx tid q r Q a b o n W T sa sb so ssb) in (params a b o n W T p36 sa sb so ssb).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure B16NLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssb : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 8 .w64 = some (.int a)
  pb : MemRead.load L.param 0 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  p6 : MemRead.load L.param 36 .w32 = some (.int p36)
  psa : MemRead.load L.param 44 .w32 = some (.int sa)
  psb : MemRead.load L.param 40 .w32 = some (.int sb)
  pso : MemRead.load L.param 48 .w32 = some (.int so)
  pssb : MemRead.load L.param 52 .w32 = some (.int ssb)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p360 : 0 ≤ p36
  p361 : p36 < 2 ^ 32
  sa0 : 0 ≤ sa
  sb0 : 0 ≤ sb
  so0 : 0 ≤ so
  ssb0 : 0 ≤ ssb
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  so1 : so < 2 ^ 31
  ssb1 : ssb < 2 ^ 31
  sa8 : sa % 8 = 0
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 10 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

theorem B16NLaunch.loaded (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) : (params a b o n W T p36 sa sb so ssb).Loaded L G := by
  launch_loaded hL

theorem facts (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so ssb := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {bt : SymTerm → SymTerm → SymTerm} {vt : SymTerm → SymTerm → SymTerm → SymTerm} (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜) :
    (kernel bt vt).Fits (params a b o n W T p36 sa sb so ssb) L G M₀ o n W T so 2 16 := by
  launch_fits 8 hL [sepA, sepB]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt : SymTerm → SymTerm → SymTerm} {vt : SymTerm → SymTerm → SymTerm → SymTerm}

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def TCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y z x' y' z' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
      z.evalVal env M = z'.evalVal env' M → (u x y z).evalVal env M = (u x' y' z').evalVal env' M

/-- The spec for a 32-bit output cell of a full window: `vt` of the contiguous input's 32-bit cell at byte
address `A` and the strided input's 16-bit elements at `B₁` (the low half's) and `B₂` (the high half's). -/
def vecSpec (vt : SymTerm → SymTerm → SymTerm → SymTerm) (A B₁ B₂ : ℤ) : SymTerm :=
  vt (cell32 (.const A)) (cell16 (.const B₁)) (cell16 (.const B₂))

/-- The spec for a 16-bit output element: `bt` of the input elements at byte addresses `A` and `B`. -/
def tailSpec (bt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := bt (cell16 (.const A)) (cell16 (.const B))

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

variable (hP : PathsOk bd bt vt) (hB : BCongr 𝕜 bt) (hQ : TCongr 𝕜 vt)
    (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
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

include hB hQ in
/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being `vt`
of the contiguous input's 32-bit cell at `a + 2 q sa + 4 (k / 2)` and the strided input's elements
`2 (k / 2)` and `2 (k / 2) + 1` (element `m` at `b + 2 q sb + 2 m ssb`); in the tail window it is the
16-bit cell `o + 2 q so + 2 k`, equal to `bt` of the contiguous input's element at `a + 2 q sa + 2 k` and the
second input's element `k`. -/
theorem binn_b16_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vt (a + 2 * ((q : ℤ) * sa) + 4 * ((k / 2 : ℕ) : ℤ))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec bt (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v):= by
  every_element 8 2 [vecSpec, tailSpec] [hB, hQ]

end

end Sol.B16N
#print axioms Sol.B16N.binn_b16_every_element
