import Sol.F32WSound
import Sol.F32Theorem
import Sol.ValueCongr

/-!
# The fp32 `where` kernel is correct for every shape meeting the launch preconditions

`where_f32_symbolic` and `where_f32_every_element`: the three-input theorems (`F32TTheorem.lean`) for
the kernel whose first input is a bool condition (one byte per element). A full window stores, for
element `4 r + j`, the choice between its two fp32 inputs by byte `j` of the condition's 32-bit word
(`utV`); a tail window stores the choice by the condition's byte read alone (`utT`). The tail's choice is
a branch on that byte, so its guard must have a value: every byte of the condition's rows that a kernel
reads is an integer (`hcond`), as a bool tensor's bytes are.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.F32W

open N IntEval

open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B env0 cell32 lo64 hi64 elem64)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The 32-to-16-bit truncation the kernel applies to a byte permute's result (`cvt.u16.u32`). -/
abbrev trunc16 : Fn1 := Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
  (CTy.int false Width.w16) (CTy.int false Width.w32) Width.w16 Width.w32

/-- A full window's stored value: byte `sel - 0x7770` of the condition word `cw` (a byte permute by
selector `sel`, truncated to 16 bits) is compared with 0; where it is 0 the value is `yv`, else `xv`. -/
def utV (sel : ℤ) (cw xv yv : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 trunc16 (.app3 .prmt cw (.const 0) (.const sel))) (.const 0))
    yv xv

/-- A tail window's stored value: the condition's byte `cb`, zero-extended to 16 bits, is compared with
0; where it is not 0 the value is `xv`, else `yv`. -/
def utT (cb xv yv : SymTerm) : SymTerm :=
  .app3 .selp (.app1 .pnot (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) cb) (.const 0)))
    xv yv

section

variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

/-- The spec for an output element in a full window: byte `sel - 0x7770` of the 32-bit condition word at
`C` chooses between the fp32 input elements at `X` and `Y`, read as halves of the 64-bit words that
hold them. -/
def vecSpec (sel C X Y : ℤ) : SymTerm := utV sel (cell32 (.const C)) (elem64 X) (elem64 Y)

/-- The spec for an output element in a tail window: the condition byte at `Cb` chooses between the
32-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell32 (.const X)) (cell32 (.const Y))

/-- **The fp32 `where` kernel for every launch satisfying `F32WLaunch`.** Thread `(c, i)` has global
index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at byte
`P = o + 4 q so`, its condition row at `Cr = c + q sc` and its input rows at `A = x + 4 q sx` and
`B = y + 4 q sy`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding the input element at `A + 16 r + 4 j` where byte `j` of the condition's
   32-bit word at `Cr + 4 r` is not 0, else the one at `B + 16 r + 4 j` (`vecSpec`).
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j` holding the
   32-bit input element at `A + 16 r + 4 j` where the condition's byte at `Cr + 4 r + j` is not 0, else
   the one at `B + 16 r + 4 j` (`tailSpec`).
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32WLaunch`; the initial memory's cells are disjoint, at most 8 bytes, and fit their
width; the condition bytes that the tail reads are integers. -/
theorem where_f32_symbolic (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (hcond : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      4 * (SH cc i).xy.r + j < n → ∃ z, M₀.load ((SH cc i).Cr + 4 * (SH cc i).xy.r + j).toNat .w8 = some (.int z))
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → 4 * (SH cc i).xy.r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH cc i).xy.P + 16 * (SH cc i).xy.r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec (30576 + (j : ℤ)) ((SH cc i).Cr + 4 * (SH cc i).xy.r)
            ((SH cc i).xy.A + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
            ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → n < 4 * (SH cc i).xy.r + 4 →
      ∀ j : ℕ, 4 * (SH cc i).xy.r + j < n → ∃ v,
        g_f.global.rd ((SH cc i).xy.P + 16 * (SH cc i).xy.r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (tailSpec ((SH cc i).Cr + 4 * (SH cc i).xy.r + (j : ℤ))
            ((SH cc i).xy.A + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
            ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ z : ℕ, (z : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ z → g_f.global.rd z = M₀.rd z) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% check hL (fun cc i ht => ok hL M₀ cc i ht (hcond cc i ht))) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun cc i ht hn j hj => ?_, fun cc i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL cc i ht; have henv := hL.loaded.env cc i; have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
     simp only [F32.Sh.t, F32.Sh.r, F32.Sh.P, F32.Sh.A, F32.Sh.B, shapeW, F32.Sh.q, ShW.xy, ShW.Cr] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec cc i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
    generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec, utV, F32.elem64, utT]; if_pos_neg); same_val henv h [])
  · have hj' : j < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := htail cc i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
    generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec, utV, F32.elem64, utT]; if_pos_neg); same_val henv h [])

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working threads and
enough CTAs (`R W ≤ 256 G`), and every condition byte `c + q sc + k` (`q < R`, `k < n`) an integer, element
`k` of row `q` ends in the 32-bit output cell `o + 4 q so + 4 k`, equal to the spec on the condition and
the two input elements at the same row and element: in a full window, byte `k mod 4` of the condition's
32-bit word at `c + q sc + 4 (k / 4)` chooses between halves of 64-bit words; in the tail window, the
condition's byte at `c + q sc + k` chooses between 32-bit cells. -/
theorem where_f32_every_element (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + ((k % 4 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 4 * ((q : ℤ) * sx) + 4 * (k : ℤ)) (y + 4 * ((q : ℤ) * sy) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 4 * ((q : ℤ) * sx) + 4 * (k : ℤ)) (y + 4 * ((q : ℤ) * sy) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  have hcond' : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ, 4 * (SH cc i).xy.r + j < n →
      ∃ z, M₀.load ((SH cc i).Cr + 4 * (SH cc i).xy.r + j).toNat .w8 = some (.int z) := by
    simp only [F32.Sh.t, F32.Sh.r, F32.Sh.P, F32.Sh.A, F32.Sh.B, shapeW, F32.Sh.q, ShW.xy, ShW.Cr]
    intro cc i ht j hj
    have hd := divFacts (by omega : 0 ≤ 256 * (cc.val : ℤ) + i.val) hL.W1
    obtain ⟨z, hz⟩ := hcond ((256 * (cc.val : ℤ) + i.val) / W).toNat (4 * ((256 * (cc.val : ℤ) + i.val) % W) + j).toNat
      (by have := Int.ediv_lt_of_lt_mul (by have := hL.W1; omega : 0 < W) (hT ▸ ht); omega) (by omega)
    rw [Int.toNat_of_nonneg hd.1, Int.toNat_of_nonneg (by omega), ← add_assoc] at hz
    exact ⟨z, hz⟩
  obtain ⟨hvec, htail, -⟩ := where_f32_symbolic hL M₀ hdisj hle8 hfit hcond' regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨cc, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨cc, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨cc, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [F32.Sh.t, F32.Sh.r, F32.Sh.P, F32.Sh.A, F32.Sh.B, shapeW, F32.Sh.q, ShW.xy, ShW.Cr] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 4) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 4) (by push_cast; omega))⟩

end
end Sol.F32W
#print axioms Sol.F32W.where_f32_symbolic
#print axioms Sol.F32W.where_f32_every_element
