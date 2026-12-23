import Sol.F32TSound
import Sol.F32Theorem

/-!
# fp32 three-input elementwise kernels are correct for every shape meeting the launch preconditions

`ternop_f32_symbolic` and `ternop_f32_every_element`: the two-input theorems (`F32Theorem.lean`) for a
kernel with three inputs, whose stored values are `ut` of each element's three inputs. A kernel
instance supplies its body, `ut` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32T
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun t_eq paramOk width_pos env0 const_ev cell32 lo64 hi64 cell32_congr lo64_congr hi64_congr
  elem64 elem64_lo elem64_hi)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value function. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def TCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y z x' y' z' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
      z.evalVal env M = z'.evalVal env' M → (u x y z).evalVal env M = (u x' y' z').evalVal env' M

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem launchFits (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.eEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.e0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1
  have := hL.W2; have := hL.n0; have := hL.n1; have := hL.p440; have := hL.p441
  have := hL.sa0; have := hL.sb0; have := hL.se0; have := hL.so0; have := hL.sa1; have := hL.sb1
  have := hL.se1; have := hL.so1
  have hab : 0 ≤ 4 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 4 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hee : 0 ≤ 4 * ((T / W) * se) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 4 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pe (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pse (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)

theorem thW_width {S : Sh3} {sw : SymGlobalWrite} (h : sw ∈ thW ut S) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shape3 a b e o n W T sa sb se so c i)

theorem hstvAll (hP : PathsOk bd ut) (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes bd (SH c i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hb p hp _ j hj
  rw [(thRes_spec hP (preT hL c i)).2.2.2.1] at hb
  unfold thB at hb
  split_ifs at hb with h1 h2
  · cases hb
  · have hW := preW hL c i (by have : (SH c i).ab.T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rw [evalV hL M₀ c i (e75 hW.1), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW.1; have hr := rFacts hW.1
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).ab.t < T) :
    (SH c i).ab.q * so ≤ (T / W) * so ∧ (SH c i).ab.q * sa ≤ (T / W) * sa ∧
      (SH c i).ab.q * sb ≤ (T / W) * sb ∧ (SH c i).ab.q * se ≤ (T / W) * se ∧
      0 ≤ (SH c i).ab.q * so ∧ 0 ≤ (SH c i).ab.q * sa ∧ 0 ≤ (SH c i).ab.q * sb ∧ 0 ≤ (SH c i).ab.q * se := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).ab.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sb0, Int.mul_le_mul_of_nonneg_right hqle hL.se0,
    Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0, Int.mul_nonneg hq.1 hL.sb0,
    Int.mul_nonneg hq.1 hL.se0⟩

theorem hrsiAll (hP : PathsOk bd ut) (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁).1
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a`, `b` or `e`
  have hin : ∃ x, sr.addr.eval (envIT (SH c₂ i₂)) = some x ∧ InRows (SH c₂ i₂) x sr.width ∧
      (SH c₂ i₂).ab.t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).ab.T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := vecR_mem hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).ab.T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).ab.T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := tailR_mem hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).ab.T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂).1
  have hA : (SH c₂ i₂).ab.A = a + 4 * ((SH c₂ i₂).ab.q * sa) := rfl
  have hB : (SH c₂ i₂).ab.B = b + 4 * ((SH c₂ i₂).ab.q * sb) := rfl
  have hC : (SH c₂ i₂).C = e + 4 * ((SH c₂ i₂).ab.q * se) := rfl
  have hWW : (SH c₂ i₂).ab.W = W := rfl
  have hW1 : (SH c₁ i₁).ab.W = W := rfl
  have hsepA := hL.sepA; have hsepB := hL.sepB; have hsepE := hL.sepE
  unfold InRows at hi
  rw [hA, hB, hC] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi | hi <;> omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega

theorem honeAll (hP : PathsOk bd ut) (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩

/-- The spec for an output element in a full window: `ut` of the input elements at byte addresses
`A`, `B` and `C`, read as halves of the 64-bit words that hold them. -/
def vecSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (elem64 A) (elem64 B) (elem64 C)
/-- The spec for an output element in a tail window: `ut` of the 32-bit input elements at `A`, `B`
and `C`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (cell32 (.const A)) (cell32 (.const B)) (cell32 (.const C))

theorem vecVal_spec (hu : TCongr 𝕜 ut) (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW3 (SH c i)) {j : ℕ} (hj : j < 4) :
    ((vecVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec ut ((SH c i).ab.A + 16 * (SH c i).ab.r + 4 * (j : ℤ)) ((SH c i).ab.B + 16 * (SH c i).ab.r + 4 * (j : ℤ))
        ((SH c i).C + 16 * (SH c i).ab.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  have hp := ptrFacts hW.1
  have hpc := ptrFacts hW.2
  have hC : (SH c i).C = (SH c i).ac.B := rfl
  interval_cases j
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e52 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e69 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e52 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e69 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e81 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e81 hW.2), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hu : TCongr 𝕜 ut) (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW3 (SH c i)) {j : ℕ} (hj : j < 4) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut ((SH c i).ab.A + 16 * (SH c i).ab.r + 4 * (j : ℤ)) ((SH c i).ab.B + 16 * (SH c i).ab.r + 4 * (j : ℤ))
        ((SH c i).C + 16 * (SH c i).ab.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  interval_cases j
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e52 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e61 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e69 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e101 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e102 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e103 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e81 hW.2), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e106 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e107 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e108 hW.2), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {S : Sh3} (h : PreW S.ab) {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW ut, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envIT S) = some (S.ab.P + 16 * S.ab.r + 4 * (j : ℤ)) ∧
      sw.val = (vecVals ut).getD j n10 := by
  have hmem : (vecW ut)[j]'(by simp [vecW]; omega) ∈ vecW ut := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n75.eval _ = _; rw [e75 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n76.eval _ = _; rw [e76 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n77.eval _ = _; rw [e77 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n78.eval _ = _; rw [e78 h]; ring_nf, rfl⟩

theorem tailW_get {S : Sh3} (h : PreW S.ab) {m j : ℕ} (hj : j < m) (hj7 : j < 4) : ∃ sw ∈ (tailW ut).take m,
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ sw.addr.eval (envIT S) = some (S.ab.P + 16 * S.ab.r + 4 * (j : ℤ)) ∧
      sw.val = (tailVals ut).getD j n10 := by
  have hmem : (tailW ut)[j]'(by simp [tailW]; omega) ∈ (tailW ut).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n72.eval _ = _; rw [e72 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n100.eval _ = _; rw [e100 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n104.eval _ = _; rw [e104 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n105.eval _ = _; rw [e105 h]; ring_nf, rfl⟩

/-- **An fp32 three-input elementwise kernel for every launch satisfying `F32TLaunch`.** Thread `(c, i)`
has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at
byte `P = o + 4 q so`, its input rows at `A = a + 4 q sa`, `B = b + 4 q sb` and `C = e + 4 q se`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `ut` of the input elements at `A + 16 r + 4 j`, `B + 16 r + 4 j` and
   `C + 16 r + 4 j`, read as halves of the 64-bit words that hold them.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `ut` of the 32-bit input elements at `A + 16 r + 4 j`, `B + 16 r + 4 j` and `C + 16 r + 4 j`.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32TLaunch` (launch shape, parameter values, alignment, no overflow, output apart
from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem ternop_f32_symbolic (hP : PathsOk bd ut) (hU : TCongr 𝕜 ut)
    (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).ab.t < T → 4 * (SH c i).ab.r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).ab.P + 16 * (SH c i).ab.r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ut ((SH c i).ab.A + 16 * (SH c i).ab.r + 4 * (j : ℤ))
            ((SH c i).ab.B + 16 * (SH c i).ab.r + 4 * (j : ℤ)) ((SH c i).C + 16 * (SH c i).ab.r + 4 * (j : ℤ))).evalVal
              env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).ab.t < T → n < 4 * (SH c i).ab.r + 4 →
      ∀ j : ℕ, 4 * (SH c i).ab.r + j < n → ∃ v,
        g_f.global.rd ((SH c i).ab.P + 16 * (SH c i).ab.r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).ab.A + 16 * (SH c i).ab.r + 4 * (j : ℤ))
            ((SH c i).ab.B + 16 * (SH c i).ab.r + 4 * (j : ℤ)) ((SH c i).C + 16 * (SH c i).ab.r + 4 * (j : ℤ))).evalVal
              env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite 36) (fun c i => mkDec (thTbl (SH c i))) (fun c i => thRes bd (SH c i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) hP.nc
    (fun c i => regMap hL M₀ c i)
    (fun c i => mkDec_sound (thTbl_sound hL M₀ c i))
    (fun c i => (thRes_spec hP (preT hL c i)).1)
    (fun c i a w _ v hv => hfit a w v hv)
    (hstvAll hP hL M₀)
    (fun c i g hg => by rw [(thRes_spec hP (preT hL c i)).2.2.2.2] at hg; cases hg)
    regs hdisj hle8 (hrsiAll hP hL M₀ hle8) (honeAll hP hL M₀)
    (fun c i sw hsw => by
      rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
      have := thW_width hsw; omega)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  -- a write of thread `(c, i)` that runs at `x` leaves its own value there
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW ut (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree sw.width u v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (preT hL c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW ut (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  -- the address of a work thread's write runs
  have runs : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envIT (SH c i)) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := vecW_get hW.1 hj
    have hp := ptrFacts hW.1; have hr := rFacts hW.1
    have hmem : sw ∈ thW ut (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).ab.T = T := rfl; omega), if_pos (by have : (SH c i).ab.n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, vecVal_spec hU hL M₀ c i hW hj]; exact hu
  · have hW := preW hL c i ht
    have hp := ptrFacts hW.1; have hr := rFacts hW.1
    have hnn : (SH c i).ab.n = n := rfl
    have hlen : j < tailLen (SH c i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := tailW_get hW.1 hlen (by omega)
    have hmem : sw ∈ thW ut (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).ab.T = T := rfl; omega), if_neg (by omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, tailVal_spec hU hL M₀ c i hW (by omega)]; exact hu
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
    obtain ⟨ht, l, u, _, wb⟩ := write_range hL M₀ c i hsw hry
    have rb := rowBounds hL c i ht
    have hr := rFacts (preW hL c i ht).1
    have hWW : (SH c i).ab.W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to the spec on the three input elements at the same offsets: read as halves of
64-bit words in a full window, as 32-bit cells in the tail window. -/
theorem ternop_f32_every_element (hP : PathsOk bd ut) (hU : TCongr 𝕜 ut)
    (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))
          (e + 4 * ((q : ℤ) * se) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * ((q : ℤ) * sa) + 4 * (k : ℤ)) (b + 4 * ((q : ℤ) * sb) + 4 * (k : ℤ))
          (e + 4 * ((q : ℤ) * se) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  obtain ⟨hvec, htail, -⟩ := ternop_f32_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hW1 := hL.W1
  have hk8 : ((k / 4 : ℕ) : ℤ) < W := by have : (k : ℤ) < 4 * W := by omega
                                         omega
  set t : ℕ := q * W.toNat + k / 4 with ht
  have htW : (t : ℤ) = q * W + (k / 4 : ℕ) := by
    rw [ht]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hsize : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have htR : (t : ℤ) < R * W := by
    rw [htW]
    have : ((q : ℤ) + 1) * W ≤ R * W := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [add_mul, one_mul] at this; omega
  have htG : t < 256 * G := by have : (t : ℤ) < 256 * G := by omega
                               exact_mod_cast this
  let c : Fin L.nctaid.size := ⟨t / 256, by rw [hsize]; omega⟩
  let i : Fin E.ntid := ⟨t % 256, by show _ < 256; omega⟩
  have hst : (SH c i).ab.t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH c i).ab.q = q := by
    show (SH c i).ab.t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hk8,
      zero_add]
  have hsr : (SH c i).ab.r = (k / 4 : ℕ) := by
    show (SH c i).ab.t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH c i).ab.P = o + 4 * ((q : ℤ) * so) := by show o + 4 * ((SH c i).ab.q * so) = _; rw [hsq]
  have hA : (SH c i).ab.A = a + 4 * ((q : ℤ) * sa) := by show a + 4 * ((SH c i).ab.q * sa) = _; rw [hsq]
  have hB : (SH c i).ab.B = b + 4 * ((q : ℤ) * sb) := by show b + 4 * ((SH c i).ab.q * sb) = _; rw [hsq]
  have hC : (SH c i).C = e + 4 * ((q : ℤ) * se) := by show e + 4 * ((SH c i).ab.q * se) = _; rw [hsq]
  have htT : (SH c i).ab.t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) (k % 4) (by omega)
    have hoff : 16 * (SH c i).ab.r + 4 * ((k % 4 : ℕ) : ℤ) = 4 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, add_assoc, hoff, hA, hB, hC] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 4)
      (by rw [hsr]; push_cast; omega)
    have hoff : 16 * (SH c i).ab.r + 4 * ((k % 4 : ℕ) : ℤ) = 4 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, add_assoc, hoff, hA, hB, hC] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.F32T

#print axioms Sol.F32T.ternop_f32_symbolic
#print axioms Sol.F32T.ternop_f32_every_element
