import Sol.F32OSound
import Sol.F32Theorem

/-!
# fp32 two-input elementwise kernels with two outer dimensions, for every shape meeting the launch preconditions

`binop_o2_symbolic`: for any grid size, row count, row length, window count, outer sizes, pointers
and strides that satisfy `F32OLaunch` (inputs strided in both outer dimensions, output dense across
them: `so1 = S0 so`), every finished run of a kernel whose paths match the records
(`PathsOk bd ut`) leaves each output element equal to `ut` of the matching inputs, and memory away
from the output unchanged.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.F32O

open N IntEval

open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell32 lo64 hi64 BCongr elem64 vecSpec tailSpec env0)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

local notation "SH" c:max i:max => (shapeO a b o n W T S0 sa0 sa1 sb0 sb1 so c i)

/-- **An fp32 two-input elementwise kernel with two outer dimensions, for every launch satisfying
`F32OLaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 4 q so`, its input rows at
`A = a + 4 off S0 sa0 sa1 q` and `B = b + 4 off S0 sb0 sb1 q`, where
`off S0 s0 s1 q = (q mod S0) s0 + (q / S0) s1`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `ut` of the input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`,
   read as halves of the 64-bit words that hold them.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `ut` of the 32-bit input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32OLaunch` (launch shape, parameter values, alignment, no overflow, output apart
from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem binop_o2_symbolic (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 4 * (SH c i).r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 4 * (SH c i).r + 4 →
      ∀ j : ℕ, 4 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ := Split.cells hP.check (by split_sizes) hL.loaded rfl (by simp [kernel, params]) hL.W1 (by have := hL.W2; omega)
    (by simp [kernel, params]) hL.T1 (by simp [kernel, params]) hL.S01 hL.S02 hL.so0 hL.o0 hL.rows (ok hL M₀) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
     simp only [F32.Sh.t, F32.Sh.r, F32.Sh.P, F32.Sh.A, F32.Sh.B, shapeO, F32.Sh.q, rowq, mul_zero, add_zero] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [F32.vecSpec, F32.tailSpec, F32.elem64]; if_pos_neg); same_val henv h [hU])
  · have hj' : j < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [F32.vecSpec, F32.tailSpec, F32.elem64]; if_pos_neg); same_val henv h [hU])

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to the spec on the input elements at byte `a + 4 off S0 sa0 sa1 q + 4 k` and
`b + 4 off S0 sb0 sb1 q + 4 k`: read as halves of
64-bit words in a full window, as 32-bit cells in the tail window. -/
theorem binop_o2_every_element (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  obtain ⟨hvec, htail, -⟩ := binop_o2_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [F32.Sh.t, F32.Sh.r, F32.Sh.P, F32.Sh.A, F32.Sh.B, shapeO, F32.Sh.q, rowq, mul_zero, add_zero] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 4) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 4) (by push_cast; omega))⟩

end
end Sol.F32O
#print axioms Sol.F32O.binop_o2_symbolic
#print axioms Sol.F32O.binop_o2_every_element
