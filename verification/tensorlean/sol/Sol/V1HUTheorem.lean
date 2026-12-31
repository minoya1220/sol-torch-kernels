import Sol.V1HUSound
import Sol.AddSymTheorem
import Sol.UnSymTheorem

/-!
# The vector-width-1 16-bit one-input kernels are correct for every shape

`v1u_b16_symbolic` and `v1u_b16_every_element`: for any grid size, row count, row length, window count,
pointers and row strides that satisfy `V1Launch`, every finished run of a kernel whose paths match
the records (`PathsOk bd u`) leaves each output element equal to `u` of the matching input element,
and memory away from the output unchanged. This is the kernel the builder launches when the row has
one element; the theorem covers any row length up to the window count.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.V1HU

open N IntEval

open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A cell16 env0)

open Sol.UnSym (UCongr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {bd : Stmt} {u : SymTerm → SymTerm}

section

variable {L : Launch 𝕜} {G : ℕ} {a o n W T p28 sa so : ℤ}

local notation "SH" c:max i:max => (shape a o n W T sa so c i)

/-- The spec for an output element: `u` of the 16-bit input element at byte address `A`. -/
def spec (u : SymTerm → SymTerm) (A : ℤ) : SymTerm := u (cell16 (.const A))

/-- **A vector-width-1 16-bit one-input kernel for every launch satisfying `V1HULaunch`.** Thread
`(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row
starts at byte `P = o + 4 q so`, its input row at `A = a + 4 q sa`.

1. If `t < T` and `r < n`, the 16-bit cell `P + 2 r` ends holding `u` of the input element at
   `A + 2 r`.
2. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 4 W)` is unchanged.

Assumptions: `V1HULaunch` (launch shape, parameter values, the output aligned to its elements, no
overflow, output apart from the inputs); the initial memory's cells are disjoint, at most 8 bytes,
and fit their width. -/
theorem v1u_b16_symbolic (hP : PathsOk bd u) (hU : UCongr 𝕜 u)
    (hL : V1HULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → (SH c i).r < n → ∃ v,
        g_f.global.rd ((SH c i).P + 2 * (SH c i).r).toNat = some ⟨.w16, v⟩ ∧
        ∀ w, (spec u ((SH c i).A + 2 * (SH c i).r)).evalVal env0 M₀ = some w →
          Val.Agree .w16 w v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, -, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn => ?_, hframe⟩
  have h := facts hL c i ht
  have henv := hL.loaded.env c i
  have hf := h
  simp only [Facts, ThreadOk, RowOk] at hf
  simp only [AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, shape, AddSym.Sh.q] at hn ⊢
  obtain ⟨v, hrd, hag⟩ := hvec c i ht (show ((1 : ℕ) : ℤ) * _ + ((1 : ℕ) : ℤ) ≤ n by push_cast; omega) 0 Nat.one_pos
  dsimp only [kernel, Width.bytes] at hrd
  refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
  generalize (256 * (c.val : ℤ) + i.val) / W = q at *
  generalize (256 * (c.val : ℤ) + i.val) % W = r at *
  ((dsimp only [spec]; if_pos_neg); same_val henv h [hU])

/-- **Every element of every row.** With `R` rows of `n ≤ W` elements, `T = R W` working threads
and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 16-bit output cell
`o + 4 q so + 4 k`, equal to `u` of the input element at the same offset. -/
theorem v1u_b16_every_element (hP : PathsOk bd u) (hU : UCongr 𝕜 u)
    (hL : V1HULaunch L G a o n W T p28 sa so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hnW : n ≤ W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ w, (spec u (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some w → Val.Agree .w16 w v := by
  obtain ⟨hvec, -⟩ := v1u_b16_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 1) hL.W1 (by norm_num) (by push_cast; omega) hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [AddSym.Sh.t, AddSym.Sh.r, AddSym.Sh.P, AddSym.Sh.A, shape, AddSym.Sh.q] at hv ⊢
  simp only [hsq, hsr] at hv
  exact (by int_congr : _ = _).mp (hv (by push_cast; omega))

end
end Sol.V1HU
#print axioms Sol.V1HU.v1u_b16_symbolic
#print axioms Sol.V1HU.v1u_b16_every_element
