import Sol.F32S3LSound
import Sol.F32Theorem
import Sol.F32TTheorem

/-!
# fp32 three-input elementwise kernels with all inputs strided are correct for every shape (two value functions)

A copy of `F32S3Theorem.lean` whose kernels store `vt` in full windows and `bt` in the tail, for
kernels such as lerp that compute the two differently.

`ternss_f32_symbolic` and `ternss_f32_every_element`: the strided one-input theorems
(`F32STheorem.lean`) for the kernel the builder compiles when all three inputs' strides along the row
are neither 0 nor 1 (`row_steps = (None, None, None)`). Element `k` of row `q` is read at
`a + 4 q sa + 4 k ssa`, `b + 4 q sb + 4 k ssb` and `d + 4 q sd + 4 k ssd`. A kernel instance supplies
its body, `bt`, `vt` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.F32S3L

open Sol.F32S3.N IntEval

open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P shape env0 cell32)

open Sol.F32T (TCongr)

open Sol.F32S (Sh.AS)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {bt vt : SymTerm → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

/-- The spec for an output element: `tt` of the 32-bit input elements at byte addresses `A`, `B` and `D`. -/
def spec (tt : SymTerm → SymTerm → SymTerm → SymTerm) (A B D : ℤ) : SymTerm :=
  tt (cell32 (.const A)) (cell32 (.const B)) (cell32 (.const D))

/-- **An fp32 three-input elementwise kernel with all inputs strided, for every launch satisfying
`F32S3Launch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 4 q so`, its input rows at `A = a + 4 q sa`,
`B = b + 4 q sb` and `D = d + 4 q sd`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `vt` of the 32-bit input elements at `A + 4 (4 r + j) ssa`,
   `B + 4 (4 r + j) ssb` and `D + 4 (4 r + j) ssd`.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `bt` of the same input elements.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32S3Launch` (launch shape, parameter values, the output aligned, no overflow, output
apart from all inputs' rows); the initial memory's cells are disjoint, at most 8 bytes, and fit their
width. -/
theorem ternss_f32_symbolic (hP : PathsOk bd bt vt) (hTb : TCongr 𝕜 bt) (hTv : TCongr 𝕜 vt)
    (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 4 * (SH c i).r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (spec vt (Sh.AS (SH c i) a sa + 4 * ((4 * (SH c i).r + j) * ssa))
          (Sh.AS (SH c i) b sb + 4 * ((4 * (SH c i).r + j) * ssb))
          (Sh.AS (SH c i) d sd + 4 * ((4 * (SH c i).r + j) * ssd))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 4 * (SH c i).r + 4 →
      ∀ j : ℕ, 4 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (spec bt (Sh.AS (SH c i) a sa + 4 * ((4 * (SH c i).r + j) * ssa))
          (Sh.AS (SH c i) b sb + 4 * ((4 * (SH c i).r + j) * ssb))
          (Sh.AS (SH c i) d sd + 4 * ((4 * (SH c i).r + j) * ssd))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [F32.shape, F32.Sh.t, F32.Sh.r, F32.Sh.P, F32S.Sh.AS, F32.Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [spec]; if_pos_neg); same_val henv h [hTb, hTv])
  · have hj' : j < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [spec]; if_pos_neg); same_val henv h [hTb, hTv])

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to `vt` (full window) or `bt` (tail window) of the 32-bit input elements at `a + 4 q sa + 4 k ssa`,
`b + 4 q sb + 4 k ssb` and `d + 4 q sd + 4 k ssd`. -/
theorem ternss_f32_every_element (hP : PathsOk bd bt vt) (hTb : TCongr 𝕜 bt) (hTv : TCongr 𝕜 vt)
    (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec vt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))
          (d + 4 * ((q : ℤ) * sd) + 4 * ((k : ℤ) * ssd))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec bt (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ssa)) (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))
          (d + 4 * ((q : ℤ) * sd) + 4 * ((k : ℤ) * ssd))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  obtain ⟨hvec, htail, -⟩ := ternss_f32_symbolic hP hTb hTv hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [F32.shape, F32.Sh.t, F32.Sh.r, F32.Sh.P, F32S.Sh.AS, F32.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 4) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 4) (by push_cast; omega))⟩

end
end Sol.F32S3L
#print axioms Sol.F32S3L.ternss_f32_symbolic
#print axioms Sol.F32S3L.ternss_f32_every_element
