import Sol.UsBSound
import Sol.AddSymTheorem
import Sol.UnSymTheorem
import Sol.ValueCongr

/-!
# 16-bit one-input elementwise kernels with a strided input are correct for every shape

`unops_b16_symbolic` and `unops_b16_every_element`: the contiguous 16-bit one-input theorems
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

open N IntEval

open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P shape env0)

open Sol.UnSym (UCongr)

open Sol.AddSym (BCongr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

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

local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

/-- **A 16-bit one-input kernel with a strided input, for every launch satisfying `UsLaunch`.**
Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output
row starts at byte `P = o + 2 q so`, its input row at `A = a + 2 q sa`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` ends holding the
   results for elements `8 r + 2 j` and `8 r + 2 j + 1`: `pt` of the 16-bit input elements at
   `A + 2 (8 r + 2 j) ss` and `A + 2 (8 r + 2 j + 1) ss`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the input element at `A + 2 (8 r + j) ss`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `UsLaunch` (launch shape, parameter values, the output aligned, no overflow, output
apart from the input's rows); the initial memory's cells are disjoint, at most 8 bytes, and fit their
width. -/
theorem unops_b16_symbolic (hP : PathsOk bd ut pt) (hU : UCongr 𝕜 ut) (hB : BCongr 𝕜 pt)
    (hL : UsLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (pkSpec pt (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j) * ss))
          (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j + 1) * ss))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + j) * ss))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, Sh.AS, AddSym.Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [pkSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hB])
  · have hj' : j < 7 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [pkSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hB])

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being
`pt` of the input elements `2 (k / 2)` and `2 (k / 2) + 1` of the row (input element `m` at
`a + 2 q sa + 2 m ss`); in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of
input element `k`. -/
theorem unops_b16_every_element (hP : PathsOk bd ut pt) (hU : UCongr 𝕜 ut) (hB : BCongr 𝕜 pt)
    (hL : UsLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (pkSpec pt (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ss))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := unops_b16_symbolic hP hU hB hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, Sh.AS, AddSym.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

end
end Sol.UsB
#print axioms Sol.UsB.unops_b16_symbolic
#print axioms Sol.UsB.unops_b16_every_element
