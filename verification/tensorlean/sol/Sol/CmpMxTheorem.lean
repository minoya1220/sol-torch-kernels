import Sol.CmpMxSound
import Sol.WarpEnv

/-!
# fp32 comparison kernels with the first input contiguous and the second strided (bool output) are correct for
every shape meeting the launch preconditions

`cmp_f32_symbolic`: for any grid size, row count, row length, window count, pointers, row
strides and the second input's element stride that satisfy `CmpLaunch`, every finished run of a kernel whose paths match the records
(`PathsOk bd c`) leaves each full window's output word equal to the four comparisons `c` of the
matching inputs packed into bytes, each tail element's output byte equal to its comparison, and
memory away from the output unchanged. `pack4_val` and `byte_val` give those values as integers:
byte `j` is 1 where the comparison holds and 0 where it does not.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
namespace Sol.CmpMx

open N IntEval Sol.WarpEnv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/

variable {bd : Stmt} {ut : Fn2}

section

variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

local notation "SH" c:max i:max => (shape a b o n W T sa sb so ssb c i)

/-- The spec for a full window: the four comparisons `c` of the first input's elements at byte
addresses `A + 4 j`, `j < 4` (read as halves of the 64-bit words at `A` and `A + 8`), with the second
input's 32-bit elements `k0 + j` at `B + 4 ((k0 + j) ssb)`, packed into one word, element `j` in byte
`j`. -/
def vecSpec (c : Fn2) (A B ssb k0 : ℤ) : SymTerm :=
  pack4 (selC c (lo64 (.const A)) (cell32 (.const (B + 4 * (k0 * ssb)))))
    (selC c (hi64 (.const A)) (cell32 (.const (B + 4 * ((k0 + 1) * ssb)))))
    (selC c (lo64 (.const (A + 8))) (cell32 (.const (B + 4 * ((k0 + 2) * ssb)))))
    (selC c (hi64 (.const (A + 8))) (cell32 (.const (B + 4 * ((k0 + 3) * ssb)))))

/-- The spec for a tail element: the comparison `c` of the 32-bit input elements at `A` and `B`, as a
byte. -/
def tailSpec (c : Fn2) (A B : ℤ) : SymTerm := byteOf (selC c (cell32 (.const A)) (cell32 (.const B)))

/-- The empty valuation: the spec terms read only initial memory. -/
def env0 : Var → Option (Val 𝕜) := fun _ => none

/-- **An fp32 comparison kernel for every launch satisfying `CmpLaunch`.** Thread `(c, i)` has
global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at byte
`P = o + q so` (1-byte bool elements), its input rows at `A = a + 4 q sa` and `B = b + 4 q sb`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): the 4-byte output word at `P + 4 r` holds the comparisons
   `c` of the first input's elements at `A + 16 r + 4 j` with the second input's elements `4 r + j` at
   `B + 4 (4 r + j) ssb`, element `j` in byte `j` (`vecSpec`; `pack4_val` gives its integer value).
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends in the byte at `P + 4 r + j`
   holding the comparison of the 32-bit input elements at `A + 16 r + 4 j` and `B + 4 (4 r + j) ssb`.
3. Every byte at least 8 bytes outside `[o, o + (T / W) so + 4 W)` is unchanged.

Assumptions: `CmpLaunch` (launch shape, parameter values, alignment, no overflow, output apart from
the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem cmp_f32_symbolic (hP : PathsOk bd ut) (hU : fn2EnvFree ut = true)
    (hL : CmpLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 4 * (SH c i).r + 4 ≤ n → ∃ v,
        g_f.global.rd ((SH c i).P + 4 * (SH c i).r).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ut ((SH c i).A + 16 * (SH c i).r) (SH c i).B ssb (4 * (SH c i).r)).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 4 * (SH c i).r + 4 →
      ∀ j : ℕ, 4 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 4 * (SH c i).r + (j : ℤ)).toNat = some ⟨.w8, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 4 * ((4 * (SH c i).r + (j : ℤ)) * ssb))).evalVal env0 M₀ = some u → Val.Agree .w8 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + (T / W) * so + 4 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hvec, htail, hframe⟩ :=
    (split_cells% hP.check hL (ok hL M₀)) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x (by simp only [kernel, Width.bytes]; omega)⟩ <;>
    (have h := facts hL c i ht; have henv := hL.loaded.env c i; have hf := h; simp only [Facts, ThreadOk, RowOk, StepOk] at hf
     simp only [shape, Sh.t, Sh.r, Sh.P, Sh.A, Sh.B, Sh.q] at *)
  · obtain ⟨v, hrd, hag⟩ := hvec c i ht hn 0 Nat.one_pos
    dsimp only [kernel, Width.bytes] at hrd
    refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [])
  · have hj' : j < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := htail c i ht hn j hj' hj
    dsimp only [kernel, Width.bytes] at hrd
    refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    generalize (256 * (c.val : ℤ) + i.val) / W = q at *
    generalize (256 * (c.val : ℤ) + i.val) % W = r at *
    interval_cases j <;> ((dsimp only [vecSpec, tailSpec]; if_pos_neg); same_val henv h [])

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` is in byte `k % 4` of the output word at
`o + q so + 4 (k / 4)`, the packed comparisons of the first input's elements from `a + 4 q sa + 16 (k / 4)`
with the second input's elements `4 (k / 4)` to `4 (k / 4) + 3` of row `b + 4 q sb`, element stride `ssb`
(full window), or is the output byte `o + q so + k`, the comparison of the 32-bit input elements at
`a + 4 q sa + 4 k` and `b + 4 q sb + 4 k ssb` (tail window). -/
theorem cmp_f32_every_element (hP : PathsOk bd ut) (hU : fn2EnvFree ut = true)
    (hL : CmpLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + 4 * ((k / 4 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * ((q : ℤ) * sa) + 16 * ((k / 4 : ℕ) : ℤ)) (b + 4 * ((q : ℤ) * sb)) ssb
          (4 * ((k / 4 : ℕ) : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + (k : ℤ)).toNat = some ⟨.w8, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ))
          (b + 4 * ((q : ℤ) * sb) + 4 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w8 u v) := by
  obtain ⟨hvec, htail, -⟩ := cmp_f32_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize := hL.loaded.size
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [shape, Sh.t, Sh.r, Sh.P, Sh.A, Sh.B, Sh.q] at hv htl
  simp only [hsq, hsr] at hv htl
  exact ⟨fun hn => (by int_congr : _ = _).mp (hv hn), fun hn => (by int_congr : _ = _).mp (htl hn (k % 4) (by push_cast; omega))⟩

/-! ## The stored values as integers -/

/-- A comparison's 0-or-1 value: 1 where `c` gives 1, 0 where it gives another value. -/
theorem selC_val {c : Fn2} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm} {u : Val 𝕜}
    (h : (SymTerm.app2 c x y).evalVal env M = some u) :
    (selC c x y).evalVal env M = some (.int (if u = .int 1 then 1 else 0)) := by
  unfold selC
  rw [show (SymTerm.app3 .selp (.app2 c x y) n10 n20).evalVal env M =
      ((SymTerm.app2 c x y).evalVal env M).bind (fun d => if d = .int 1 then (n10 : SymTerm).evalVal env M
        else (n20 : SymTerm).evalVal env M) from rfl, h, Option.bind_some]
  split_ifs <;> rfl

/-- Four 0-or-1 results packed by the kernel's two byte permutes: result `j` in byte `j`. -/
theorem pack4_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s0 s1 s2 s3 : SymTerm} {b0 b1 b2 b3 : Bool}
    (h0 : s0.evalVal env M = some (.int (if b0 then 1 else 0)))
    (h1 : s1.evalVal env M = some (.int (if b1 then 1 else 0)))
    (h2 : s2.evalVal env M = some (.int (if b2 then 1 else 0)))
    (h3 : s3.evalVal env M = some (.int (if b3 then 1 else 0))) :
    (pack4 s0 s1 s2 s3).evalVal env M = some (.int ((if b0 then 1 else 0) + 256 * (if b1 then 1 else 0) +
      65536 * (if b2 then 1 else 0) + 16777216 * (if b3 then 1 else 0))) := by
  simp only [pack4, SymTerm.evalVal, h0, h1, h2, h3, n115, n127]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- A 0-or-1 result as the byte the tail stores. -/
theorem byte_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s : SymTerm} {b : Bool}
    (h : s.evalVal env M = some (.int (if b then 1 else 0))) :
    (byteOf s).evalVal env M = some (.int (if b then 1 else 0)) := by
  rw [show (byteOf s).evalVal env M = (s.evalVal env M).bind (fun d => Fn1.evalVal M (Fn1.cvtData none
      { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false Width.w8)
      (CTy.int false Width.w16) Width.w8 Width.w16) d) from rfl, h]
  cases b <;> rfl

end
end Sol.CmpMx
#print axioms Sol.CmpMx.cmp_f32_symbolic
#print axioms Sol.CmpMx.cmp_f32_every_element
#print axioms Sol.CmpMx.pack4_val
#print axioms Sol.CmpMx.byte_val
