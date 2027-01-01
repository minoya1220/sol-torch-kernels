import Sol.F32SPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.F32UTheorem

/-!
# fp32 one-input elementwise kernels with a strided input are correct for every shape

`unops_f32_every_element`: the contiguous one-input theorems
(`F32UTheorem.lean`) for the kernel the builder compiles when the input's stride along the row is
neither 0 nor 1 (`row_steps = (None,)`). Element `k` of row `q` is read at `a + 4 q sa + 4 k ss`. A
kernel instance supplies its body, `ut` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32S
open IntEval
open Sol.F32 (cell32 env0)
open Sol.F32U (UCongr)

section
variable {cx tid q r Q a o n W T p28 sa so ss : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so ss : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ss)) 1 ∧ StepOk r W ss

node_values (h : Facts cx tid q r Q a o n W T sa so ss) in (params a o n W T p28 sa so ss).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32SLaunch (L : Launch 𝕜) (G : ℕ) (a o n W T p28 sa so ss : ℤ) : Prop where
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
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ss) + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ss) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

theorem F32SLaunch.loaded (hL : F32SLaunch L G a o n W T p28 sa so ss) : (params a o n W T p28 sa so ss).Loaded L G := by
  launch_loaded hL

theorem facts (hL : F32SLaunch L G a o n W T p28 sa so ss) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a o n W T sa so ss := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm} (hL : F32SLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜) :
    (kernel ut).Fits (params a o n W T p28 sa so ss) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

/-- The spec for an output element: `ut` of the 32-bit input element at byte address `A`. -/
def spec (ut : SymTerm → SymTerm) (A : ℤ) : SymTerm := ut (cell32 (.const A))

variable (hP : PathsOk bd ut) (hU : UCongr 𝕜 ut)
    (hL : F32SLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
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
`o + 4 q so + 4 k`, equal to `ut` of the 32-bit input element at `a + 4 q sa + 4 k ss`. -/
theorem unops_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec ut (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v:= by
  every_element 4 1 [spec] [hU]

end

end Sol.F32S
#print axioms Sol.F32S.unops_f32_every_element
