import Sol.T16WSound
import Sol.F32WTheorem
import Sol.T16Theorem

/-!
# The bf16 and fp16 `where` kernels are correct for every shape meeting the launch preconditions

`where16_symbolic` and `where16_every_element`, for either kernel's body (`IsBody`), with the instances
`where_bf16_every_element` and `where_f16_every_element`. The fp32 kernel's proof (`F32WTheorem.lean`)
on the 16-bit three-input kernel's layout (`T16Theorem.lean`). A full window stores four 32-bit cells,
each two 16-bit elements: element `8 r + 2 j + h` (`h < 2`) is the choice between its two inputs by byte
`2 (j mod 2) + h` of the condition's 32-bit word at `Cr + 8 r + 4 (j / 2)` (`vtW`). A tail window stores
16-bit elements, each the choice by the condition's byte read alone (`utT`), whose guard needs the byte
to be an integer (`hcond`), as a bool tensor's bytes are.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.T16W

open N IntEval

open Sol.T16 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B Sh.C env0 cell32 cell16)

open Sol.F32W (trunc16 utV utT cell8)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A full window's stored 32-bit cell: its low element is the choice by condition byte `s0 - 0x7770`
of the word `cw` between the low halves of the input cells `xw` and `yw`, its high element the choice by
byte `s1 - 0x7770` between their high halves. -/
def vtW (s0 s1 : ℤ) (cw xw yw : SymTerm) : SymTerm :=
  .app2 (.packD .b32) (utV s0 cw (.app1 (.lo .b32) xw) (.app1 (.lo .b32) yw))
    (utV s1 cw (.app1 (.hi .b32) xw) (.app1 (.hi .b32) yw))

section

variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

/-- The spec for a full window's 32-bit output cell: with `s = 0x7770 + 2 h`, bytes `2 h` and `2 h + 1`
of the condition's 32-bit word at `Cw` choose, for its low and high 16-bit elements, between the
halves of the input cells at `X` and `Y`. -/
def vecSpec (s Cw X Y : ℤ) : SymTerm := vtW s (s + 1) (cell32 (.const Cw)) (cell32 (.const X)) (cell32 (.const Y))

/-- The spec for a tail window's 16-bit output element: the condition byte at `Cb` chooses between the
16-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell16 (.const X)) (cell16 (.const Y))

/-- **The bf16 and fp16 `where` kernels for every launch satisfying `T16WLaunch`.** Thread `(c, i)` has
global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at byte
`P = o + 2 q so`, its condition row at `Cr = c + q sc` and its input rows at `B = x + 2 q sx` and
`C = y + 2 q sy`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` (elements `8 r + 2 j`
   and `8 r + 2 j + 1`) ends holding, for each of its two elements, the input element from the cell at
   `B + 16 r + 4 j` where its condition byte is not 0, else the one from the cell at `C + 16 r + 4 j`;
   the condition bytes are bytes `2 (j mod 2)` and `2 (j mod 2) + 1` of the 32-bit word at
   `Cr + 8 r + 4 (j / 2)` (`vecSpec`).
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j` holding the
   input element at `B + 16 r + 2 j` where the condition's byte at `Cr + 8 r + j` is not 0, else the one
   at `C + 16 r + 2 j` (`tailSpec`).
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `T16WLaunch`; the initial memory's cells are disjoint, at most 8 bytes, and fit their
width; the condition bytes that the tail reads are integers. -/
theorem where16_symbolic {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (hcond : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      8 * (SH cc i).xy.r + j < n → ∃ z, M₀.load ((SH cc i).Cr + 8 * (SH cc i).xy.r + j).toNat .w8 = some (.int z))
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init b L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → 8 * (SH cc i).xy.r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH cc i).xy.P + 16 * (SH cc i).xy.r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec (30576 + 2 * ((j % 2 : ℕ) : ℤ)) ((SH cc i).Cr + 8 * (SH cc i).xy.r + 4 * ((j / 2 : ℕ) : ℤ))
            ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
            ((SH cc i).xy.C + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → n < 8 * (SH cc i).xy.r + 8 →
      ∀ j : ℕ, 8 * (SH cc i).xy.r + j < n → ∃ v,
        g_f.global.rd ((SH cc i).xy.P + 16 * (SH cc i).xy.r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ((SH cc i).Cr + 8 * (SH cc i).xy.r + (j : ℤ))
            ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 2 * (j : ℤ))
            ((SH cc i).xy.C + 16 * (SH cc i).xy.r + 2 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w16 u v) ∧
    (∀ z : ℕ, (z : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ z → g_f.global.rd z = M₀.rd z) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% (check hb) hL (fun cc i ht => ok hL M₀ cc i ht (hcond cc i ht))) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun cc i ht hn j hj => ?_, fun cc i ht hn j hj => ?_, hframe⟩ <;>
    (have h := facts hL cc i ht; have henv := hL.loaded.env cc i; have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
     simp only [T16.Sh.t, T16.Sh.r, T16.Sh.P, T16.Sh.B, T16.Sh.C, shapeW, T16.Sh.q, ShW.xy, ShW.Cr] at hn hj ⊢)
  · obtain ⟨v, hrd, hag⟩ := hvec cc i ht hn j hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
    generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec, vtW, F32W.utT, F32W.utV]; if_pos_neg); same_val henv h [])
  · have hj' : j < 8 := by omega
    obtain ⟨v, hrd, hag⟩ := htail cc i ht hn j hj' hj
    refine ⟨v, hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
    generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec, vtW, F32W.utT, F32W.utV]; if_pos_neg); same_val henv h [])

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working threads and
enough CTAs (`R W ≤ 256 G`), and every condition byte `c + q sc + k` (`q < R`, `k < n`) an integer,
element `k` of row `q` ends correct. In a full window it sits in the 32-bit output cell
`o + 2 q so + 4 (k / 2)`, packed with its neighbor; that cell equals the spec in which bytes
`2 ((k / 2) mod 2)` and `2 ((k / 2) mod 2) + 1` of the condition's 32-bit word at `c + q sc + 4 (k / 4)`
choose between halves of the input cells at the same offsets. In the tail window it is the 16-bit cell
`o + 2 q so + 2 k`, the choice by the condition's byte at `c + q sc + k` between the 16-bit input
elements at the same offsets. -/
theorem where16_every_element {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init b L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  have hcond' : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ, 8 * (SH cc i).xy.r + j < n →
      ∃ z, M₀.load ((SH cc i).Cr + 8 * (SH cc i).xy.r + j).toNat .w8 = some (.int z) := by
    simp only [T16.Sh.t, T16.Sh.r, T16.Sh.P, T16.Sh.B, T16.Sh.C, shapeW, T16.Sh.q, ShW.xy, ShW.Cr]
    intro cc i ht j hj
    have hd := divFacts (by omega : 0 ≤ 256 * (cc.val : ℤ) + i.val) hL.W1
    obtain ⟨z, hz⟩ := hcond ((256 * (cc.val : ℤ) + i.val) / W).toNat (8 * ((256 * (cc.val : ℤ) + i.val) % W) + j).toNat
      (by have := Int.ediv_lt_of_lt_mul (by have := hL.W1; omega : 0 < W) (hT ▸ ht); omega) (by omega)
    rw [Int.toNat_of_nonneg hd.1, Int.toNat_of_nonneg (by omega), ← add_assoc] at hz
    exact ⟨z, hz⟩
  obtain ⟨hvec, htail, -⟩ := where16_symbolic hb hL M₀ hdisj hle8 hfit hcond' regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨cc, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 8) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨cc, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨cc, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [T16.Sh.t, T16.Sh.r, T16.Sh.P, T16.Sh.B, T16.Sh.C, shapeW, T16.Sh.q, ShW.xy, ShW.Cr] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn (k % 8 / 2) (by omega)), fun hn => (by int_congr : _ = _).mp (htl hn (k % 8) (by push_cast; omega))⟩

/-- The bf16 kernel's instance of `where16_every_element`. -/
theorem where_bf16_every_element (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.T16WBody.whrB L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) :=
  where16_every_element (Or.inl rfl) hL M₀ hdisj hle8 hfit regs hrun hfin R hT hn8 hG hcond q k hq hk

/-- The fp16 kernel's instance of `where16_every_element`. -/
theorem where_f16_every_element (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.T16WBody.whrH L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) :=
  where16_every_element (Or.inr rfl) hL M₀ hdisj hle8 hfit regs hrun hfin R hT hn8 hG hcond q k hq hk

end
end Sol.T16W
#print axioms Sol.T16W.where16_symbolic
#print axioms Sol.T16W.where_bf16_every_element
#print axioms Sol.T16W.where_f16_every_element
