import Sol.CmpNxPaths
import Sol.GridCore
import Sol.CmpSpec

/-!
# fp32 comparison kernels with the first input strided and the second contiguous (bool output) are correct for
every shape meeting the launch preconditions

`cmp_f32_every_element`: for any grid size, row count, row length, window count, pointers, row
strides and the first input's element stride that satisfy `CmpLaunch`, every finished run of a kernel whose paths match the records
(`PathsOk bd c`) leaves each full window's output word equal to the four comparisons `c` of the
matching inputs packed into bytes, each tail element's output byte equal to its comparison, and
memory away from the output unchanged. `pack4_val` and `byte_val` give those values as integers:
byte `j` is 1 where the comparison holds and 0 where it does not.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.CmpNx
open IntEval Sol.WarpEnv

section
variable {cx tid q r Q a b o n W T p36 sa sb so ssa : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (4 * W) 4 ∧ RowOk b 4 q Q sb (16 * W) 16 ∧
    RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧ StepOk r W ssa

node_values (h : Facts cx tid q r Q a b o n W T sa sb so ssa) in (params a b o n W T p36 sa sb so ssa).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure CmpLaunch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssa : ℤ) : Prop where
  loaded : (params a b o n W T p36 sa sb so ssa).Loaded L G
  sizes : Sizes n W T
  rowsB : Rows b (elem := 4) (stride := sb) (align := 16) (Q := T / W) (span := 16 * W)
  rowsA : Rows a (elem := 4) (stride := sa) (align := 1) (Q := T / W) (span := 16 * (W * ssa))
  rowsO : Rows o (elem := 1) (stride := so) (align := 4) (Q := T / W) (span := 4 * W)
  stepA : 0 ≤ ssa ∧ ssa < 2 ^ 31
  rows : n ≤ so ∨ T ≤ W
  sepB : b + 4 * ((T / W) * sb) + 16 * W + 8 ≤ o ∨ o + (T / W) * so + 4 * W + 8 ≤ b
  sepA : a + 4 * ((T / W) * sa) + 16 * (W * ssa) + 12 ≤ o ∨ o + (T / W) * so + 4 * W + 8 ≤ a

def cell32 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w32) x
def lo64 (x : SymTerm) : SymTerm := .app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)
def hi64 (x : SymTerm) : SymTerm := .app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa : ℤ}

theorem facts (hL : CmpLaunch L G a b o n W T p36 sa sb so ssa) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (c.val : ℤ) + i.val < T) :
    Facts c.val i.val ((256 * (c.val : ℤ) + i.val) / W) ((256 * (c.val : ℤ) + i.val) % W) (T / W) a b o n W T sa sb so ssa := by
  launch_facts hL c i ht

/-- The launch fits the windows that `kernel` records. -/
theorem fits {cmp : Fn2} (hL : CmpLaunch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜) :
    (kernel cmp).Fits (params a b o n W T p36 sa sb so ssa) L G M₀ o n W T so 1 4 := by
  launch_fits 4 hL [sepB, sepA]

end

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : Fn2}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa : ℤ}

/-- The spec for a full window: the four comparisons `c` of the first input's 32-bit elements
`k0 + j`, `j < 4`, at `A + 4 ((k0 + j) ssa)`, with the second input's elements at byte addresses `B + 4 j`
(read as halves of the 64-bit words at `B` and `B + 8`), packed into one word, element `j` in byte
`j`. -/
def vecSpec (c : Fn2) (A B ssa k0 : ℤ) : SymTerm :=
  pack4 (selC c (cell32 (.const (A + 4 * (k0 * ssa)))) (lo64 (.const B)))
    (selC c (cell32 (.const (A + 4 * ((k0 + 1) * ssa)))) (hi64 (.const B)))
    (selC c (cell32 (.const (A + 4 * ((k0 + 2) * ssa)))) (lo64 (.const (B + 8))))
    (selC c (cell32 (.const (A + 4 * ((k0 + 3) * ssa)))) (hi64 (.const (B + 8))))

/-- The spec for a tail element: the comparison `c` of the 32-bit input elements at `A` and `B`, as a
byte. -/
def tailSpec (c : Fn2) (B A : ℤ) : SymTerm := byteOf (selC c (cell32 (.const B)) (cell32 (.const A)))

/-- The empty valuation: the spec terms read only initial memory. -/
def env0 : Var → Option (Val 𝕜) := fun _ => none

variable (hP : PathsOk bd ut) (hU : fn2EnvFree ut = true)
    (hL : CmpLaunch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ b w v, M₀.load b w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hP hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged. -/
theorem unchanged (x : ℕ) (hx : (x : ℤ) + 8 ≤ o ∨ o + (T / W) * so + 4 * W + 8 ≤ x) :
    g_f.global.rd x = M₀.rd x :=
  (Split.cells hP.check (fits hL M₀) hdisj hle8 hfit regs hrun hfin).2.2 x (by omega)

include hU in
/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` is in byte `k % 4` of the output word at
`o + q so + 4 (k / 4)`, the packed comparisons of the first input's elements `4 (k / 4)` to
`4 (k / 4) + 3` of row `a + 4 q sa`, element stride `ssa`, with the second input's elements from
`b + 4 q sb + 16 (k / 4)` (full window), or is the output byte `o + q so + k`, the comparison of the
32-bit input elements at `a + 4 q sa + 4 k ssa` and `b + 4 q sb + 4 k` (tail window). -/
theorem cmp_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + 4 * ((k / 4 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * ((q : ℤ) * sa)) (b + 4 * ((q : ℤ) * sb) + 16 * ((k / 4 : ℕ) : ℤ)) ssa
          (4 * ((k / 4 : ℕ) : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + (k : ℤ)).toNat = some ⟨.w8, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa))
          (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w8 u v):= by
  every_element 4 4 [vecSpec, tailSpec] []

end

end Sol.CmpNx
#print axioms Sol.CmpNx.cmp_f32_every_element
