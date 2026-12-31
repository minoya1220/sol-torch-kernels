import Sol.F32SSound
import Sol.F32Theorem
import Sol.F32UTheorem

/-!
# fp32 one-input elementwise kernels with a strided input are correct for every shape

`unops_f32_symbolic` and `unops_f32_every_element`: the contiguous one-input theorems
(`F32UTheorem.lean`) for the kernel the builder compiles when the input's stride along the row is
neither 0 nor 1 (`row_steps = (None,)`). Element `k` of row `q` is read at `a + 4 q sa + 4 k ss`. A
kernel instance supplies its body, `ut` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.F32S

open N IntEval

open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P shape env0 cell32)

open Sol.F32U (UCongr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {ut : SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so ss : ℤ}

local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

/-- The spec for an output element: `ut` of the 32-bit input element at byte address `A`. -/
def spec (ut : SymTerm → SymTerm) (A : ℤ) : SymTerm := ut (cell32 (.const A))

/-- **An fp32 one-input elementwise kernel with a strided input, for every launch satisfying
`F32SLaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 4 q so`, its input row at `A = a + 4 q sa`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `ut` of the 32-bit input element at `A + 4 (4 r + j) ss`.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `ut` of the 32-bit input element at `A + 4 (4 r + j) ss`.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32SLaunch` (launch shape, parameter values, the output aligned, no overflow, output
apart from the input's rows); the initial memory's cells are disjoint, at most 8 bytes, and fit their
width. -/
theorem unops_f32_symbolic (hP : PathsOk bd ut) (hU : UCongr 𝕜 ut)
    (hL : F32SLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 4 * (SH c i).r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (spec ut (Sh.AS (SH c i) a sa + 4 * ((4 * (SH c i).r + j) * ss))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 4 * (SH c i).r + 4 →
      ∀ j : ℕ, 4 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (spec ut (Sh.AS (SH c i) a sa + 4 * ((4 * (SH c i).r + j) * ss))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [F32.shape, F32.Sh.t, F32.Sh.r, F32.Sh.P, Sh.AS, F32.Sh.q] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [spec]; if_pos_neg); same_val henv h [hU])
  · have hj' : j < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [spec]; if_pos_neg); same_val henv h [hU])

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to `ut` of the 32-bit input element at `a + 4 q sa + 4 k ss`. -/
theorem unops_f32_every_element (hP : PathsOk bd ut) (hU : UCongr 𝕜 ut)
    (hL : F32SLaunch L G a o n W T p28 sa so ss) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (spec ut (a + 4 * ((q : ℤ) * sa) + 4 * ((k : ℤ) * ss))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v := by
  obtain ⟨hvec, htail, -⟩ := unops_f32_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [F32.shape, F32.Sh.t, F32.Sh.r, F32.Sh.P, Sh.AS, F32.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  by_cases hn : (4 : ℤ) * (k / 4 : ℕ) + 4 ≤ n
  · exact (by int_congr : _ = _).mp (hv hn (k % 4) (by omega))
  · exact (by int_congr : _ = _).mp (htl (by omega) (k % 4) (by push_cast; omega))

end
end Sol.F32S
#print axioms Sol.F32S.unops_f32_symbolic
#print axioms Sol.F32S.unops_f32_every_element
