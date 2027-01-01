import Sol.F32NPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32STheorem

/-!
# fp32 two-input elementwise kernels with a strided first input and a contiguous second input

`binn_f32_every_element`: the kernel the builder compiles when the first input's
stride along the row is neither 0 nor 1 and the second input is contiguous (`row_steps = (None, 1)`).
It is the `F32M` kernel with the inputs' parameters exchanged, and the statements are `F32M`'s with the
same names: `a`, `sa` are the CONTIGUOUS input's pointer and row stride (the second torch input,
parameters 8 and 44) and `b`, `sb`, `ssb` the STRIDED input's (the first torch input, parameters 0, 40
and 52). So in `vt x y` and `bt x y` the first argument `x` is the second torch input's element and `y`
the first torch input's. A kernel instance supplies its body, `bt`, `vt` and the path checks
(`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32N
open IntEval
open Sol.F32 (cell32 env0 BCongr elem64 lo64 hi64)

section
variable {cx tid q r Q a b o n W T p36 sa sb so ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * W) 16 ∧
    RowOk b 4 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssb

node_values (h : Facts cx tid q r Q a b o n W T sa sb so ssb) in (params a b o n W T p36 sa sb so ssb).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32NLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssb : ℤ) : Prop where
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
  sa4 : sa % 4 = 0
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

theorem F32NLaunch.loaded (hL : F32NLaunch L G a b o n W T p36 sa sb so ssb) : (params a b o n W T p36 sa sb so ssb).Loaded L G := by
  launch_loaded hL

theorem facts (hL : F32NLaunch L G a b o n W T p36 sa sb so ssb) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so ssb := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {bt vt : SymTerm → SymTerm → SymTerm} (hL : F32NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜) :
    (kernel bt vt).Fits (params a b o n W T p36 sa sb so ssb) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA, sepB]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt vt : SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

/-- The spec for an output element in a full window: `vt` of the contiguous input's element at byte address
`A`, read as a half of a 64-bit word, and the strided input's 32-bit element at `B`. -/
def vecSpec (vt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := vt (elem64 A) (cell32 (.const B))

/-- The spec for an output element in a tail window: `bt` of the 32-bit input elements at `A` and `B`. -/
def tailSpec (bt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := bt (cell32 (.const A)) (cell32 (.const B))

variable (hP : PathsOk bd bt vt) (hB : BCongr 𝕜 bt) (hV : BCongr 𝕜 vt)
    (hL : F32NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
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
`o + 4 q so + 4 k`: in a full window equal to `vt` of the contiguous input's element at `a + 4 q sa + 4 k`
(as a half of a 64-bit word) and the strided input's element at `b + 4 q sb + 4 k ssb`, in a tail window
equal to `bt` of the same elements. -/
theorem binn_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vt (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec bt (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v):= by
  every_element 4 1 [vecSpec, tailSpec, F32.elem64] [hB, hV]

end

end Sol.F32N
#print axioms Sol.F32N.binn_f32_every_element
