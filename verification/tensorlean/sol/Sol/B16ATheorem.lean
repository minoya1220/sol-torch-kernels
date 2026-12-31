import Sol.B16ASound
import Sol.AddSymTheorem

/-!
# 16-bit two-input kernels with a broadcast FIRST input are correct for every shape

`bcastA_b16_symbolic` and `bcastA_b16_every_element`: `B16BTheorem.lean`'s theorems for a bf16 or fp16
kernel whose FIRST input has row stride 0, so each row reads one 16-bit element of it. In `B16ALaunch`
and in these statements, `a`, `sa` (and `A`) name the vector input, which is the kernel's second
argument (parameters 8 and 44), and `b`, `sb` (and `bS`) the broadcast input, its first argument
(parameters 0 and 40). `vf j` and `ut` take the vector input's data first and the broadcast element
second. A kernel instance supplies its body, `ut` (tail windows), `vf` (one function per 32-bit output
cell of the vector path) and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.B16A

open N IntEval

open Sol.B16B (bS)

open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell32 cell16 BCongr env0)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm} {vf : Nat → SymTerm → SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

local notation "SH" c:max i:max => (shape a b o n W T sa sb so c i)

/-- The spec for 32-bit output cell `j` of a full window: `vf j` of the vector input's 32-bit cell at
byte address `A` and the broadcast 16-bit element at `B`. -/
def vecSpec (vf : Nat → SymTerm → SymTerm → SymTerm) (j : Nat) (A B : ℤ) : SymTerm :=
  vf j (cell32 (.const A)) (cell16 (.const B))

/-- The spec for a 16-bit output element: `ut` of the input elements at `A` and `B`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (cell16 (.const A)) (cell16 (.const B))

/-- **A 16-bit two-input kernel with a broadcast second input, for every launch satisfying
`B16ALaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 2 q so`, its vector input's row at `A = a + 2 q sa`,
and the row's one broadcast element is at `Bs = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` (elements
   `8 r + 2 j`, `8 r + 2 j + 1`) ends holding `vf j` of the vector input's cell at `A + 16 r + 4 j`
   and the 16-bit element at `Bs`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the vector input's element at `A + 16 r + 2 j` and the element at `Bs`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `B16ALaunch` (launch shape, parameter values, alignment of the vector input and the
output, no overflow, output apart from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem bcastA_b16_symbolic (hP : PathsOk bd ut vf) (hU : BCongr 𝕜 ut) (hV : ∀ j, BCongr 𝕜 (vf j))
    (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec vf j ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
     simp only [AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, B16B.bS, shape, AddSym.Sh.q] at hn hj ⊢)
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
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour and equal to
`vf ((k % 8) / 2)` of the vector input's cell at the same offset and the row's broadcast element at
`b + 2 q sb`; in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of the vector
input's element at the same offset and that broadcast element. -/
theorem bcastA_b16_every_element (hP : PathsOk bd ut vf) (hU : BCongr 𝕜 ut) (hV : ∀ j, BCongr 𝕜 (vf j))
    (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vf ((k % 8) / 2) (a + 2 * ((q : ℤ) * sa) + 4 * (k / 2 : ℕ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := bcastA_b16_symbolic hP hU hV hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, B16B.bS, shape, AddSym.Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

end
end Sol.B16A
#print axioms Sol.B16A.bcastA_b16_symbolic
#print axioms Sol.B16A.bcastA_b16_every_element
