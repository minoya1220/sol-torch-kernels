import Sol.UsBBSound
import Sol.AddSymTheorem
import Sol.QuadCongr

/-!
# 16-bit two-input elementwise kernels with both inputs strided are correct for every shape

`binss_b16_symbolic` and `binss_b16_every_element`: the strided 16-bit one-input theorems
(`UsBTheorem.lean`) for the kernel the builder compiles when both inputs' strides along the row are
neither 0 nor 1 (`row_steps = (None, None)`). Element `k` of row `q` is read at `a + 2 q sa + 2 k ssa`
and `b + 2 q sb + 2 k ssb`. The stored value is `bt` of the two input elements in a tail window, and
`qt` of the four input elements behind each 32-bit store of a full window. A kernel instance supplies
its body, `bt`, `qt` and the path checks (`PathsOk`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.UsBB

open N IntEval

open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P shape env0)

open Sol.AddSym (BCongr)

open Sol.UsB (Sh.AS cell16)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {bt : SymTerm → SymTerm → SymTerm} {qt : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm}

/-- The spec for a 32-bit output cell of a full window: `qt` of the 16-bit input elements at byte
addresses `A₁`, `B₁` (the low half's operands) and `A₂`, `B₂` (the high half's). -/
def pkSpec (qt : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) (A₁ B₁ A₂ B₂ : ℤ) : SymTerm :=
  qt (cell16 (.const A₁)) (cell16 (.const B₁)) (cell16 (.const A₂)) (cell16 (.const B₂))

/-- The spec for a 16-bit output element: `bt` of the input elements at byte addresses `A` and `B`. -/
def tailSpec (bt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := bt (cell16 (.const A)) (cell16 (.const B))

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

/-- **A 16-bit two-input kernel with both inputs strided, for every launch satisfying `UsBBLaunch`.**
Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output
row starts at byte `P = o + 2 q so`, its input rows at `A = a + 2 q sa` and `B = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` ends holding `qt`
   of input elements `8 r + 2 j` (at `A + 2 (8 r + 2 j) ssa` and `B + 2 (8 r + 2 j) ssb`) and
   `8 r + 2 j + 1`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `bt` of the input elements at `A + 2 (8 r + j) ssa` and `B + 2 (8 r + j) ssb`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `UsBBLaunch` (launch shape, parameter values, the output aligned, no overflow, output
apart from both inputs' rows); the initial memory's cells are disjoint, at most 8 bytes, and fit their
width. -/
theorem binss_b16_symbolic (hP : PathsOk bd bt qt) (hB : BCongr 𝕜 bt) (hQ : QCongr 𝕜 qt)
    (hL : UsBBLaunch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (pkSpec qt (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
          (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec bt (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + j) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, UsB.Sh.AS, AddSym.Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [pkSpec, tailSpec]; if_pos_neg); same_val henv h [hB, hQ])
  · have hj' : j < 7 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [pkSpec, tailSpec]; if_pos_neg); same_val henv h [hB, hQ])

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being `qt`
of input elements `2 (k / 2)` and `2 (k / 2) + 1` of both inputs (element `m` at `a + 2 q sa + 2 m ssa`
and `b + 2 q sb + 2 m ssb`); in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `bt`
of input element `k` of each. -/
theorem binss_b16_every_element (hP : PathsOk bd bt qt) (hB : BCongr 𝕜 bt) (hQ : QCongr 𝕜 qt)
    (hL : UsBBLaunch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (pkSpec qt (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec bt (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ssa)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := binss_b16_symbolic hP hB hQ hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [AddSym.shape, AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, UsB.Sh.AS, AddSym.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

end
end Sol.UsBB
#print axioms Sol.UsBB.binss_b16_symbolic
#print axioms Sol.UsBB.binss_b16_every_element
