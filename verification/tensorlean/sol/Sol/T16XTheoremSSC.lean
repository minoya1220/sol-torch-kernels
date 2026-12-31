import Sol.T16XSoundSSC
import Sol.AddSymTheorem
import Sol.T16Theorem
import Sol.HexCongr

/-!
# bf16 and fp16 three-input elementwise kernels with mixed strides (input 1 strided, input 2 strided, input 3 contiguous)

`ternx_b16_symbolic` and `ternx_b16_every_element`: the kernel the builder compiles for these row steps (vector
width 8). A contiguous input's element `k` of row `q` is read at `p + 2 q sp + 2 k`, a strided input's at `p + 2
q sp + 2 k ssp`. In a full window the kernel reads each contiguous input as 32-bit cells (two elements each) and
stores, in each 32-bit output cell, `ht` of the six operands behind it (a strided input's two elements, a
contiguous input's cell in both of its places); in a tail window it stores `ut` of the three 16-bit input
elements. A kernel instance supplies its body, `ut`, `ht` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.T16XSSC

open IntEval

open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P shape env0)

open Sol.AddSym (Sh.A Sh.B cell32)

open Sol.UsB (Sh.AS cell16)

open Sol.T16 (TCongr)

open Sol.T16S (HCongr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}
  {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa ssb : ℤ}

local notation "SH" c:max i:max => (shape e o o n W T se so so c i)

/-- The spec for a 32-bit output cell in a full window: `ht` of its six operands, a contiguous input's
32-bit cell at byte address `A` (in both of its places) and a strided input's two 16-bit elements at
`A₀` and `A₁`. -/
def vecSpec (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) (A₀ A₁ B₀ B₁ C : ℤ) : SymTerm :=
  ht (cell16 (.const A₀)) (cell16 (.const B₀)) (cell32 (.const C)) (cell16 (.const A₁)) (cell16 (.const B₁)) (cell32 (.const C))

/-- The spec for a 16-bit output element in a tail window: `ut` of the input elements at `A`, `B`, `C`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

/-- **A 16-bit three-input elementwise kernel with mixed strides (input 1 strided, input 2 strided, input 3 contiguous), for every launch
satisfying `T16XLaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 2 q so`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` ends holding `ht`
   of its six operands: each contiguous input's 32-bit cell `16 r + 4 j` bytes into its row (elements
   `8 r + 2 j` and `8 r + 2 j + 1`), in both of its places, and each strided input's elements
   `8 r + 2 j` and `8 r + 2 j + 1`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the three inputs' elements `8 r + j`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `T16XLaunch` (launch shape, parameter values, the contiguous inputs and the output aligned, no
overflow, output apart from all three inputs' rows); the initial memory's cells are disjoint, at most 8
bytes, and fit their width. -/
theorem ternx_b16_symbolic (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16XLaunch L G a b e o n W T p44 sa sb se so ssa ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ht (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j) * ssa))
          (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))
          ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + j) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))
          ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, UsB.Sh.AS, AddSym.Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hH])
  · have hj' : j < 8 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [hU, hH])

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it sits
in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being `ht` of the
operands behind it (a contiguous input's 32-bit cell at `p + 2 q sp + 4 (k / 2)`, a strided input's
elements `2 (k / 2)` and `2 (k / 2) + 1`, element `m` at `p + 2 q sp + 2 m ssp`); in the tail window it
is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of the three inputs' elements `k` (a contiguous
input's at `p + 2 q sp + 2 k`). -/
theorem ternx_b16_every_element (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16XLaunch L G a b e o n W T p44 sa sb se so ssa ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ht (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssa))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ssa)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb)) (e + 2 * ((q : ℤ) * se) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := ternx_b16_symbolic hP hU hH hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, UsB.Sh.AS, AddSym.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

end
end Sol.T16XSSC
#print axioms Sol.T16XSSC.ternx_b16_symbolic
#print axioms Sol.T16XSSC.ternx_b16_every_element
