import Sol.F32Sound

/-!
# fp32 two-input elementwise kernels are correct for every shape meeting the launch preconditions

`binop_f32_symbolic`: for any grid size, row count, row length, window count, pointers and row
strides that satisfy `F32Launch`, every finished run of a kernel whose paths match the records
(`PathsOk bd ut`) leaves each output element equal to `ut` of the matching inputs, and memory away
from the output unchanged.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32
open N Sol.AddConc IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm}

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def BCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y x' y' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
      (u x y).evalVal env M = (u x' y').evalVal env' M

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

local notation "SH" c:max i:max => (shape a b o n W T sa sb so c i)

/-- The fp32 element at byte address `X` as the vector path reads it: a half of the 8-byte-aligned
64-bit word that holds it (low half if `X` is 8-byte aligned, else high half). -/
def elem64 (X : ℤ) : SymTerm := if X % 8 = 0 then lo64 (.const X) else hi64 (.const (X - 4))

/-- The spec for an output element in a full window: `ut` of the input elements at byte addresses `A`
(of `a`) and `B` (of `b`), read as halves of 64-bit words. -/
def vecSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (elem64 A) (elem64 B)
/-- The spec for an output element in a tail window: `ut` of the 32-bit input elements at `A` and `B`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (cell32 (.const A)) (cell32 (.const B))

/-- The empty valuation: the spec terms read only initial memory. -/
def env0 : Var → Option (Val 𝕜) := fun _ => none

/-- Equal addresses load equal values. -/
theorem cell_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm} (h : x.evalVal env M = y.evalVal env' M) :
    (cell32 x).evalVal env M = (cell32 y).evalVal env' M ∧ (lo64 x).evalVal env M = (lo64 y).evalVal env' M ∧
      (hi64 x).evalVal env M = (hi64 y).evalVal env' M := by
  simp only [cell32, lo64, hi64, SymTerm.evalVal, h, and_self]

theorem elem64_lo {X : ℤ} (h : X % 8 = 0) : elem64 X = lo64 (.const X) := by simp [elem64, h]
theorem elem64_hi {X : ℤ} (h : X % 8 = 4) : elem64 X = hi64 (.const (X - 4)) := by simp [elem64, h]

theorem val_spec (hu : BCongr 𝕜 ut) (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) {j : ℕ} (hj : j < 4) (s : Sh) (hs : s = SH c i) :
    (vecVals ut)[j].evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec ut (s.A + 16 * s.r + 4 * (j : ℤ)) (s.B + 16 * s.r + 4 * (j : ℤ))).evalVal env0 M₀ ∧
    (tailVals ut)[j].evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut (s.A + 16 * s.r + 4 * (j : ℤ)) (s.B + 16 * s.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  subst hs
  have hp := ptrFacts hW
  have ev : ∀ {x : SymTerm} {z z' : ℤ}, x.eval (envI (SH c i)) = some z → z = z' →
      x.evalVal (gridEnvV L E.ntid c i) M₀ = (SymTerm.const z').evalVal env0 M₀ := fun h hz =>
    dec_of_val (envI_sound hL c i) (fun a w z h => by simp [envI] at h) h hz
  constructor
  · simp only [vecSpec]
    interval_cases j
    all_goals
      first | rw [elem64_lo (by omega), elem64_lo (by omega)] | rw [elem64_hi (by omega), elem64_hi (by omega)]
      apply hu
    all_goals first
      | exact (cell_congr (ev (by value hW) (by push_cast; ring))).2.1
      | exact (cell_congr (ev (by value hW) (by push_cast; ring))).2.2
  · interval_cases j <;> (apply hu <;> exact (cell_congr (ev (by value hW) (by push_cast; ring))).1)

/-- **An fp32 two-input elementwise kernel for every launch satisfying `F32Launch`.** Thread `(c, i)`
has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at
byte `P = o + 4 q so`, its input rows at `A = a + 4 q sa` and `B = b + 4 q sb`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `ut` of the input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`,
   read as halves of the 64-bit words that hold them.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `ut` of the 32-bit input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32Launch` (launch shape, parameter values, alignment, no overflow, output apart
from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem binop_f32_symbolic (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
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
  obtain ⟨hcells, hframe⟩ := window_cells hpsE (launchFits hL) hL.cluster (by decide) hL.W1 hL.so0 hL.o0
    (hL.rows.imp_left (by intro h; omega)) hP.nc (envI_sound hL) (fun c i a w z h => by simp [envI] at h)
    (regMap hL M₀) (fun c i => path_run hP (preT hL c i)) (fun c i => path_ok (ut := ut) hL M₀ c i _ rfl)
    hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩ <;> have hW := preW hL c i ht
  · have e : path ut (SH c i) = vecP ut := by
      unfold path; rw [ite_eq_right (by show ¬ T ≤ _; omega), ite_eq_left (by exact hn)]
    obtain ⟨v, hrd, hag⟩ := hcells c i j (by rw [e]; exact hj)
    exact ⟨v, hrd, fun u hu => hag u (by simp only [e]; exact (val_spec hU hL M₀ c i hW hj _ rfl).1.trans hu)⟩
  · have e : path ut (SH c i) = tailP ut (tailLen (SH c i)) := by
      unfold path; rw [ite_eq_right (by show ¬ T ≤ _; omega), ite_eq_right (by show ¬ _ ≤ n; omega)]
    have hj4 : j < 4 := by have := rFacts hW; omega
    have hlen : j < tailLen (SH c i) := by unfold tailLen; show j < (n - _).toNat; omega
    obtain ⟨v, hrd, hag⟩ := hcells c i j (by rw [e]; simp only [tailP, List.length_take]; exact lt_min hlen hj4)
    exact ⟨v, hrd, fun u hu => hag u (by
      simp only [e, tailP, List.getElem_take]; exact (val_spec hU hL M₀ c i hW hj4 _ rfl).2.trans hu)⟩

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to the spec on the input elements at the same offsets: read as halves of
64-bit words in a full window, as 32-bit cells in the tail window. -/
theorem binop_f32_every_element (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  obtain ⟨hvec, htail, -⟩ := binop_f32_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hsize : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  obtain ⟨c, i, hc, hi, ht, hsq, hsr⟩ := thread_of_element (K := 4) hL.W1 (by norm_num) hn8 hG hq hk
  have hr4 : 16 * ((k / 4 : ℕ) : ℤ) + 4 * ((k % 4 : ℕ) : ℤ) = 4 * k := by push_cast; omega
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ (by rw [hT]; exact ht)
  simp only [Sh.P, Sh.A, Sh.B, Sh.q, Sh.r, Sh.t, shape, hsq, hsr] at hv htl
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have := hv hn (k % 4) (by omega)
    simpa only [add_assoc, hr4] using this
  · have := htl hn (k % 4) (by push_cast; omega)
    simpa only [add_assoc, hr4] using this

end
end Sol.F32

#print axioms Sol.F32.binop_f32_symbolic
#print axioms Sol.F32.binop_f32_every_element
