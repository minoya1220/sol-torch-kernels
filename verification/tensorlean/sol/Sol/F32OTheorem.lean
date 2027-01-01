import Sol.F32OPaths
import Sol.GridCore
import Sol.NodeEval2
import Sol.F32Theorem

/-!
# fp32 two-input elementwise kernels with two outer dimensions, for every shape meeting the launch preconditions

`binop_o2_every_element`: for any grid size, row count, row length, window count, outer sizes, pointers
and strides that satisfy `F32OLaunch` (inputs strided in both outer dimensions, output dense across
them: `so1 = S0 so`), every finished run of a kernel whose paths match the records
(`PathsOk bd ut`) leaves each output element equal to `ut` of the matching inputs, and memory away
from the output unchanged.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32O
open IntEval
open Sol.F32 (cell32 lo64 hi64 BCongr elem64 vecSpec tailSpec env0)

section
/-- Row `q`'s offset in elements for outer strides `s0`, `s1`. -/
def off (S0 s0 s1 q : ℤ) : ℤ := (q % S0) * s0 + (q / S0) * s1

variable {cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧
    (0 ≤ a ∧ 0 ≤ off S0 sa0 sa1 q ∧ off S0 sa0 sa1 q ≤ ((S0 - 1) * sa0 + Q / S0 * sa1) ∧
    ((S0 - 1) * sa0 + Q / S0 * sa1) < 2 ^ 31 ∧ a + 4 * ((S0 - 1) * sa0 + Q / S0 * sa1) + 16 * W + 64 < 2 ^ 62 ∧
    (a + 4 * off S0 sa0 sa1 q) % 16 = 0) ∧
    (0 ≤ b ∧ 0 ≤ off S0 sb0 sb1 q ∧ off S0 sb0 sb1 q ≤ ((S0 - 1) * sb0 + Q / S0 * sb1) ∧
    ((S0 - 1) * sb0 + Q / S0 * sb1) < 2 ^ 31 ∧ b + 4 * ((S0 - 1) * sb0 + Q / S0 * sb1) + 16 * W + 64 < 2 ^ 62 ∧
    (b + 4 * off S0 sb0 sb1 q) % 16 = 0) ∧ 1 ≤ S0 ∧ S0 < 2 ^ 31 ∧ so1 = S0 * so ∧ 0 ≤ sa0 ∧ sa0 < 2 ^ 31 ∧ 0 ≤ sa1 ∧
    sa1 < 2 ^ 31 ∧ 0 ≤ sb0 ∧ sb0 < 2 ^ 31 ∧ 0 ≤ sb1 ∧ sb1 < 2 ^ 31 ∧ 0 ≤ so ∧ so < 2 ^ 31 ∧ 0 ≤ so1 ∧ so1 < 2 ^ 31

theorem eQ (h : Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : N.nQ.eval ((params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env cx tid) = some q := (h.1.eval 28 rfl rfl rfl).2.2

theorem eO (h : Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : N.nO.eval ((params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env cx tid) = some (q * so) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := so) (s1 := so1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [he]; linear_combination so * Int.emod_add_ediv_mul q S0) (by omega)
theorem eA (h : Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : N.nA.eval ((params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env cx tid) = some (off S0 sa0 sa1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sa0) (s1 := sa1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)
theorem eB (h : Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : N.nB.eval ((params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env cx tid) = some (off S0 sb0 sb1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sb0) (s1 := sb1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)

node_values (h : Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) in (params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. `S0`, `S1` are the outer
sizes; each tensor's row `q` starts at `ptr + 4 ((q mod S0) s0 + (q / S0) s1)`. The output is dense
across the outer dimensions (`so1 = S0 so`). -/
structure F32OLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  pS0 : MemRead.load L.param 36 .w32 = some (.int S0)
  pS1 : MemRead.load L.param 40 .w32 = some (.int S1)
  psa0 : MemRead.load L.param 44 .w32 = some (.int sa0)
  psa1 : MemRead.load L.param 48 .w32 = some (.int sa1)
  psb0 : MemRead.load L.param 52 .w32 = some (.int sb0)
  psb1 : MemRead.load L.param 56 .w32 = some (.int sb1)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  pso1 : MemRead.load L.param 64 .w32 = some (.int so1)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  S01 : 1 ≤ S0
  S02 : S0 < 2 ^ 31
  S10 : 0 ≤ S1
  S11 : S1 < 2 ^ 32
  sa00 : 0 ≤ sa0
  sa01 : sa0 < 2 ^ 31
  sa10 : 0 ≤ sa1
  sa11 : sa1 < 2 ^ 31
  sb00 : 0 ≤ sb0
  sb01 : sb0 < 2 ^ 31
  sb10 : 0 ≤ sb1
  sb11 : sb1 < 2 ^ 31
  so0 : 0 ≤ so
  so1' : so < 2 ^ 31
  so10 : 0 ≤ so1
  so11 : so1 < 2 ^ 31
  sa04 : sa0 % 4 = 0
  sa14 : sa1 % 4 = 0
  sb04 : sb0 % 4 = 0
  sb14 : sb1 % 4 = 0
  so4 : so % 4 = 0
  so1e : so1 = S0 * so
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  b16 : b % 16 = 0
  o16 : o % 16 = 0
  qa : (S0 - 1) * sa0 + ((T / W) / S0) * sa1 < 2 ^ 31
  qb : (S0 - 1) * sb0 + ((T / W) / S0) * sb1 < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((S0 - 1) * sb0 + ((T / W) / S0) * sb1) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((S0 - 1) * sb0 + ((T / W) / S0) * sb1) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

theorem F32OLaunch.loaded (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : (params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1).Loaded L G := by
  have := qle hL.W1 hL.T0 hL.so0
  have := (off_le hL.S01 hL.sa00 hL.sa10 le_rfl (Int.ediv_nonneg hL.T0 (by have := hL.W1; omega) : 0 ≤ T / W))
  have := (off_le hL.S01 hL.sb00 hL.sb10 le_rfl (Int.ediv_nonneg hL.T0 (by have := hL.W1; omega) : 0 ≤ T / W))
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 := by
  have h1 := hL.loaded.t_lt c i
  have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by omega
  have hq := (divFacts ht0 hL.W1).1
  have hqQ := Int.ediv_le_ediv (by have := hL.W1; omega : 0 < W) ht.le
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1' hL.qo hL.oEnd hL.o16 hL.so4 rfl,
    off_row hL.a0 hL.S01 hL.sa00 hL.sa10 hL.sa04 hL.sa14 hq hqQ rfl rfl hL.qa hL.aEnd hL.a16,
    off_row hL.b0 hL.S01 hL.sb00 hL.sb10 hL.sb04 hL.sb14 hq hqQ rfl rfl hL.qb hL.bEnd hL.b16,
    hL.S01, hL.S02, hL.so1e, hL.sa00, hL.sa01, hL.sa10, hL.sa11, hL.sb00, hL.sb01, hL.sb10, hL.sb11, hL.so0, hL.so1', hL.so10, hL.so11⟩

/-- The launch fits the windows that `kernel` records. -/
theorem fits {ut : SymTerm → SymTerm → SymTerm} (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜) :
    (kernel ut).Fits (params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) L G M₀ o n W T so 4 16 := by
  launch_fits 4 hL [sepA, sepB]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

variable (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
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
`o + 4 q so + 4 k`, equal to the spec on the input elements at byte `a + 4 off S0 sa0 sa1 q + 4 k` and
`b + 4 off S0 sb0 sb1 q + 4 k`: read as halves of
64-bit words in a full window, as 32-bit cells in the tail window. -/
theorem binop_o2_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v):= by
  every_element 4 1 [F32.vecSpec, F32.tailSpec, F32.elem64] [hU]

end

end Sol.F32O
#print axioms Sol.F32O.binop_o2_every_element
