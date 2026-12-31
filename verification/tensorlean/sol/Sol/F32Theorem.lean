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

theorem launchFits (hL : F32Launch L G a b o n W T p36 sa sb so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.p360; have := hL.p361
  have := hL.sa0; have := hL.sb0; have := hL.so0; have := hL.sa1; have := hL.sb1; have := hL.so1
  have hab : 0 ≤ 4 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 4 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 4 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)


local notation "SH" c:max i:max => (shape a b o n W T sa sb so c i)

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ (SH c i).q * sa ≤ (T / W) * sa ∧ (SH c i).q * sb ≤ (T / W) * sb ∧
      0 ≤ (SH c i).q * so ∧ 0 ≤ (SH c i).q * sa ∧ 0 ≤ (SH c i).q * sb := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sb0, Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0,
    Int.mul_nonneg hq.1 hL.sb0⟩

/-- Every read lies in a row of `a` or `b`, 8 bytes away from the output. -/
theorem thR_far (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ rd ∈ thR (SH c i), ∃ x, rd.addr.eval (envI (SH c i)) = some x ∧
      (x + rd.width.bytes + 8 ≤ o ∨ o + 4 * (T / W * so) + 16 * W + 8 ≤ x) := by
  intro rd hrd
  have hTT : (SH c i).T = T := rfl
  have fin : (SH c i).t < T → (∃ x, rd.addr.eval (envI (SH c i)) = some x ∧ InRows (SH c i) x rd.width) →
      ∃ x, rd.addr.eval (envI (SH c i)) = some x ∧
        (x + rd.width.bytes + 8 ≤ o ∨ o + 4 * (T / W * so) + 16 * W + 8 ≤ x) := by
    rintro ht ⟨x, hx, hi⟩
    have rb := rowBounds hL c i ht
    have hr : (SH c i).r < W := (rFacts (preW hL c i ht)).2
    have hr0 := (rFacts (preW hL c i ht)).1
    have hA : (SH c i).A = a + 4 * ((SH c i).q * sa) := rfl
    have hB : (SH c i).B = b + 4 * ((SH c i).q * sb) := rfl
    have := hL.sepA; have := hL.sepB
    unfold InRows at hi
    rw [hA, hB] at hi
    exact ⟨x, hx, by rcases hi with hi | hi <;> omega⟩
  unfold thR at hrd
  split_ifs at hrd with h1 h2
  · cases hrd
  · exact fin (by omega) (vecR_mem (preW hL c i (by omega)) hrd).2
  · exact fin (by omega) (tailR_mem (preW hL c i (by omega)) hrd).2

theorem thB_fits (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ thB (SH c i), ∃ x, bb.addr.eval (envI (SH c i)) = some x ∧ x + bb.len * bb.width.bytes < 2 ^ 64 := by
  intro bb hb
  have hTT : (SH c i).T = T := rfl
  unfold thB at hb
  split_ifs at hb with h1 h2
  · cases hb
  · have hW := preW hL c i (by omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    have := ptrFacts hW; have := rFacts hW
    exact ⟨_, e67 hW, by simp only [Width.bytes]; push_cast; omega⟩
  · cases hb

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

theorem cell32_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (cell32 x).evalVal env M = (cell32 y).evalVal env' M := by
  simp only [cell32, SymTerm.evalVal, h]

theorem lo64_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (lo64 x).evalVal env M = (lo64 y).evalVal env' M := by
  simp only [lo64, SymTerm.evalVal, h]

theorem hi64_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (hi64 x).evalVal env M = (hi64 y).evalVal env' M := by
  simp only [hi64, SymTerm.evalVal, h]

theorem const_ev (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (z : ℤ) :
    (SymTerm.const z).evalVal env M = some (.int z) := rfl

theorem elem64_lo {X : ℤ} (h : X % 8 = 0) : elem64 X = lo64 (.const X) := by simp [elem64, h]
theorem elem64_hi {X : ℤ} (h : X % 8 = 4) : elem64 X = hi64 (.const (X - 4)) := by simp [elem64, h]

theorem vecVal_spec (hu : BCongr 𝕜 ut) (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) {j : ℕ} (hj : j < 4) :
    ((vecVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  have hp := ptrFacts hW
  interval_cases j
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e52 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e52 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e71 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e72 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e71 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e72 hW), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hu : BCongr 𝕜 ut) (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) {j : ℕ} (hj : j < 4) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  interval_cases j
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e52 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e92 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e93 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e71 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e72 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e96 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e97 hW), const_ev]; congr 2; try (push_cast; ring)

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
  have work : ∀ c i, thVals ut (SH c i) ≠ [] → (SH c i).t < T := fun c i h => by
    by_contra hc
    exact h (if_pos (by show T ≤ _; omega))
  obtain ⟨hcells, hframe⟩ := window_cells 4 16 (block := block) (ps := ps) (body := bd) (rm := nzRewrite 28)
    (tbl := fun c i => thTbl (SH c i)) (G := fun _ _ => []) (w := fun _ _ => .w32) (n := n) (o := o) (T := T)
    le_rfl hL.W1 hL.so0 hL.o0 (by norm_num) (by norm_num) (hL.rows.imp_left (by intro h; omega))
    hpsE (launchFits hL) hL.cluster (by decide) hP.nc
    (envI_sound hL) (fun c i a w z h => by simp [envI] at h) (regMap hL M₀)
    (fun c i => thRun hP (preT hL c i)) (thTbl_sound hL M₀) (fun c i g hg => by cases hg)
    (fun c i => thW_run (preW hL c i))
    (fun c i hne => by
      have ht := work c i hne
      have hp := ptrFacts (preW hL c i ht)
      have hlen := thVals_length (ut := ut) (preT hL c i)
      have hTT : (SH c i).T = T := rfl
      have hnn : (SH c i).n = n := rfl
      rw [if_neg (by omega), hnn] at hlen
      have hr : (256 * (c.val : ℤ) + i.val) % W = (SH c i).r := rfl
      refine ⟨ht, ?_, ?_, ?_⟩
      · simp only [Width.bytes]; split_ifs at hlen <;> push_cast <;> omega
      · rw [hr]; simp only [Width.bytes]; split_ifs at hlen <;> push_cast <;> omega
      · show ((SH c i).P + 16 * (SH c i).r) % 4 = 0; omega)
    (fun c i => thR_far hL c i) (fun c i => thB_fits hL c i) hdisj hle8 hfit regs hrun hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, hframe⟩
  · have e : thVals ut (SH c i) = vecVals ut := by
      unfold thVals; rw [if_neg (by show ¬ T ≤ _; omega), if_pos (by exact hn)]
    obtain ⟨v, hrd, hag⟩ := hcells c i j (by rw [e]; exact hj)
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    simp only [e]
    rw [← List.getD_eq_getElem _ n10 hj, vecVal_spec hU hL M₀ c i (preW hL c i ht) hj]; exact hu
  · have e : thVals ut (SH c i) = (tailVals ut).take (tailLen (SH c i)) := by
      unfold thVals; rw [if_neg (by show ¬ T ≤ _; omega), if_neg (by show ¬ _ ≤ n; omega)]
    have hj4 : j < 4 := by have := rFacts (preW hL c i ht); omega
    have hlen : j < tailLen (SH c i) := by unfold tailLen; show j < (n - _).toNat; omega
    obtain ⟨v, hrd, hag⟩ := hcells c i j (by rw [e, List.length_take]; exact lt_min hlen hj4)
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    simp only [e, List.getElem_take]
    rw [← List.getD_eq_getElem _ n10 hj4, tailVal_spec hU hL M₀ c i (preW hL c i ht) hj4]; exact hu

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
