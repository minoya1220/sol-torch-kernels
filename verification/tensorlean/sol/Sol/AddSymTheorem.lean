import Sol.AddSymSound

/-!
# The add kernel is correct for every shape meeting the launch preconditions

`binop_bf16_symbolic`: for any grid size, row count, row length, window count, pointers and row
strides that satisfy `AddLaunch`, every finished run of the kernel leaves each output element
equal to `add.rn.bf16` of the matching inputs, and memory away from the output unchanged.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.AddSym

open N IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {ut vt : SymTerm → SymTerm → SymTerm}

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def BCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y x' y' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
      (u x y).evalVal env M = (u x' y').evalVal env' M

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

local notation "SH" c:max i:max => (shape a b o n W T sa sb so c i)

/-- The spec for a 32-bit output cell: `vt` of the input cells at byte addresses `A` (of `a`) and
`B` (of `b`). -/
def vecSpec (vt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := vt (cell32 (.const A)) (cell32 (.const B))

/-- The spec for a 16-bit output element: `ut` of the input elements at `A` and `B`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (cell16 (.const A)) (cell16 (.const B))

/-- The empty valuation: the spec terms read only initial memory. -/
def env0 : Var → Option (Val 𝕜) := fun _ => none

/-- **The add kernel for every launch satisfying `AddLaunch`.** Thread `(c, i)` has global index
`t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at byte
`P = o + 2 q so`, its input rows at `A = a + 2 q sa` and `B = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` (elements
   `8 r + 2 j`, `8 r + 2 j + 1`) ends holding `vt` of the input cells
   at `A + 16 r + 4 j` and `B + 16 r + 4 j`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the input elements at `A + 16 r + 2 j` and `B + 16 r + 2 j`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `AddLaunch` (launch shape, parameter values, alignment, no overflow, output apart
from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem binop_bf16_symbolic (hP : PathsOk bd ut vt) (hU : BCongr 𝕜 ut) (hV : BCongr 𝕜 vt)
    (hL : AddLaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec vt ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 2 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
     simp only [shape, Sh.t, Sh.r, Sh.P, Sh.A, Sh.B, Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hV])
  · have hj' : j < 7 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hV])

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour and equal to the
spec on the inputs at the same offsets; in the tail window it is the 16-bit cell `o + 2 q so + 2 k`. -/
theorem binop_bf16_every_element (hP : PathsOk bd ut vt) (hU : BCongr 𝕜 ut) (hV : BCongr 𝕜 vt)
    (hL : AddLaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vt (a + 2 * ((q : ℤ) * sa) + 4 * (k / 2 : ℕ)) (b + 2 * ((q : ℤ) * sb) + 4 * (k / 2 : ℕ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := binop_bf16_symbolic hP hU hV hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [shape, Sh.t, Sh.r, Sh.P, Sh.A, Sh.B, Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

end
end Sol.AddSym
#print axioms Sol.AddSym.binop_bf16_symbolic
#print axioms Sol.AddSym.binop_bf16_every_element
