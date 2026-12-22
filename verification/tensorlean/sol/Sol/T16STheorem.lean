import Sol.T16SSound
import Sol.UsBTheorem
import Sol.HexCongr
import Sol.T16Theorem

/-!
# 16-bit three-input elementwise kernels with all inputs strided are correct for every shape

`ternss_b16_symbolic` and `ternss_b16_every_element`: the two-input strided 16-bit theorems
(`UsBBTheorem.lean`) with a third strided input, for the kernel the builder compiles when all three
inputs' strides along the row are neither 0 nor 1 (`row_steps = (None, None, None)`). Element `k` of row
`q` is read at `a + 2 q sa + 2 k ssa`, `b + 2 q sb + 2 k ssb` and `e + 2 q se + 2 k sse`. The stored value
is `ut` of the three input elements in a tail window, and `ht` of the six input elements behind each
32-bit store of a full window. A kernel instance supplies its body, `ut`, `ht` and the path checks
(`PathsOk`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16S
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun shape t_eq paramOk env0 const_ev)
open Sol.UnSym (cell16_congr width_pos)
open Sol.T16 (TCongr)
open Sol.UsB (PreS Sh.AS envIS cell16)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}
  {ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm}

/-- The spec for a 32-bit output cell of a full window: `ht` of the 16-bit input elements at byte
addresses `A₁`, `B₁`, `C₁` (the low half's operands) and `A₂`, `B₂`, `C₂` (the high half's). -/
def hexSpec (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm)
    (A₁ B₁ C₁ A₂ B₂ C₂ : ℤ) : SymTerm :=
  ht (cell16 (.const A₁)) (cell16 (.const B₁)) (cell16 (.const C₁)) (cell16 (.const A₂))
    (cell16 (.const B₂)) (cell16 (.const C₂))
/-- The spec for a 16-bit output element: `ut` of the input elements at byte addresses `A`, `B`, `C`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  ut (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so ssa ssb sse : ℤ}

theorem launchFits (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.eEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.e0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1
  have := hL.W2; have := hL.n0; have := hL.n1; have := hL.p440; have := hL.p441
  have := hL.sa0; have := hL.sb0; have := hL.se0; have := hL.so0; have := hL.sa1; have := hL.sb1
  have := hL.se1; have := hL.so1
  have := hL.ssa0; have := hL.ssa1; have := hL.ssb0; have := hL.ssb1; have := hL.sse0; have := hL.sse1
  have hssa : 0 ≤ 2 * ((8 * W) * ssa) := by have := hL.ssa0; positivity
  have hssb : 0 ≤ 2 * ((8 * W) * ssb) := by have := hL.ssb0; positivity
  have hsse : 0 ≤ 2 * ((8 * W) * sse) := by have := hL.sse0; positivity
  have hee : 0 ≤ 2 * ((T / W) * se) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hab : 0 ≤ 2 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 2 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 2 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact paramOk hL.pssa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pssb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psse (by omega) (by simp only [Width.bits]; omega)


theorem thW_width {s : Sh} {sw : SymGlobalWrite} (h : sw ∈ thW ut ht s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tail7W, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

theorem hstvAll (hP : PathsOk bd ut ht) (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes bd (SH c i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hb p hp _ j hj
  rw [(thRes_spec hP (preT hL c i)).2.2.2.1] at hb
  unfold thB at hb
  split_ifs at hb with h1 h2
  · cases hb
  · have hW := preW hL c i (by have : (SH c i).T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rw [evalV hL M₀ c i (e53 hW a sa ssa b sb ssb e se sse), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW; have hr := rFacts hW
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ (SH c i).q * sa ≤ (T / W) * sa ∧
      0 ≤ (SH c i).q * so ∧ 0 ≤ (SH c i).q * sa ∧ (SH c i).q * sb ≤ (T / W) * sb ∧ 0 ≤ (SH c i).q * sb ∧
      (SH c i).q * se ≤ (T / W) * se ∧ 0 ≤ (SH c i).q * se := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0, Int.mul_le_mul_of_nonneg_right hqle hL.sb0,
    Int.mul_nonneg hq.1 hL.sb0, Int.mul_le_mul_of_nonneg_right hqle hL.se0, Int.mul_nonneg hq.1 hL.se0⟩

theorem hrsiAll (hP : PathsOk bd ut ht) (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁)
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a`, `b` or `e`
  have hin : ∃ x, sr.addr.eval (envI3 (SH c₂ i₂) a sa ssa b sb ssb e se sse) = some x ∧
      InRows (SH c₂ i₂) a sa ssa b sb ssb e se sse x sr.width ∧
      (SH c₂ i₂).t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := vecR_mem hW (preS3 hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)) hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := tailR_mem hW (preS3 hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)) hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂)
  have hA : Sh.AS (SH c₂ i₂) a sa = a + 2 * ((SH c₂ i₂).q * sa) := rfl
  have hB : Sh.AS (SH c₂ i₂) b sb = b + 2 * ((SH c₂ i₂).q * sb) := rfl
  have hC : Sh.AS (SH c₂ i₂) e se = e + 2 * ((SH c₂ i₂).q * se) := rfl
  have hWW : (SH c₂ i₂).W = W := rfl
  have hW1 : (SH c₁ i₁).W = W := rfl
  have hsepA := hL.sepA
  have hsepB := hL.sepB
  have hsepE := hL.sepE
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi | hi
    · unfold UsB.InRows at hi
      rw [hA, hWW] at hi
      omega
    · unfold UsB.InRows at hi
      rw [hB, hWW] at hi
      omega
    · unfold UsB.InRows at hi
      rw [hC, hWW] at hi
      omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega


theorem honeAll (hP : PathsOk bd ut ht) (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩


theorem vecVal_spec (hh : HCongr 𝕜 ht) (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) (hS : PreS3 (SH c i) a sa ssa b sb ssb e se sse)
    {j : ℕ} (hj : j < 4) :
    ((vecVals ht).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (hexSpec ht (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j) * ssa))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
        (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + 2 * j) * sse))
        (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssa))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))
        (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + 2 * j + 1) * sse))).evalVal env0 M₀ := by
  interval_cases j
  · show SymTerm.evalVal _ _ (hk ht n68 n86 n104 n70 n88 n106) = _
    unfold hk hexSpec
    apply hh
    · apply cell16_congr; rw [evalV hL M₀ c i (e68 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e86 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e104 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e70 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e88 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e106 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (hk ht n71 n89 n107 n72 n90 n108) = _
    unfold hk hexSpec
    apply hh
    · apply cell16_congr; rw [evalV hL M₀ c i (e71 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e89 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e107 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e72 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e90 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e108 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (hk ht n73 n91 n109 n74 n92 n110) = _
    unfold hk hexSpec
    apply hh
    · apply cell16_congr; rw [evalV hL M₀ c i (e73 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e91 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e109 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e74 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e92 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e110 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (hk ht n75 n93 n111 n76 n94 n112) = _
    unfold hk hexSpec
    apply hh
    · apply cell16_congr; rw [evalV hL M₀ c i (e75 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e93 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e111 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e76 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e94 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e112 hW hS), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hu : TCongr 𝕜 ut) (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) (hS : PreS3 (SH c i) a sa ssa b sb ssb e se sse)
    {j : ℕ} (hj : j < 7) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + j) * ssa))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))
        (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + j) * sse))).evalVal env0 M₀ := by
  interval_cases j
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e68 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e86 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e104 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e156 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e159 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e162 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e166 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e169 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e172 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e176 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e179 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e182 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e186 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e189 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e192 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e197 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e200 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e203 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hu
    · apply cell16_congr; rw [evalV hL M₀ c i (e207 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e210 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e213 hW hS), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW ht, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envI3 s a sa ssa b sb ssb e se sse) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧
      sw.val = (vecVals ht).getD j n10 := by
  interval_cases j
  · exact ⟨⟨n10, n53, Width.w32, hk ht n68 n86 n104 n70 n88 n106⟩, by simp [vecW, hk, cell16], rfl, rfl, by rw [e53 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n55, Width.w32, hk ht n71 n89 n107 n72 n90 n108⟩, by simp [vecW, hk, cell16], rfl, rfl, by rw [e55 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n56, Width.w32, hk ht n73 n91 n109 n74 n92 n110⟩, by simp [vecW, hk, cell16], rfl, rfl, by rw [e56 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n58, Width.w32, hk ht n75 n93 n111 n76 n94 n112⟩, by simp [vecW, hk, cell16], rfl, rfl, by rw [e58 h]; ring_nf, rfl⟩

theorem tailW_get {s : Sh} (h : PreW s) {a sa ssa b sb ssb e se sse : ℤ} {m j : ℕ} (hj : j < m) (hj7 : j < 7) : ∃ sw ∈ (tail7W ut).take m,
    sw.guard = .const 1 ∧ sw.width = .w16 ∧ sw.addr.eval (envI3 s a sa ssa b sb ssb e se sse) = some (s.P + 16 * s.r + 2 * (j : ℤ)) ∧
      sw.val = (tailVals ut).getD j n10 := by
  have hmem : (tail7W ut)[j]'(by simp [tail7W]; omega) ∈ (tail7W ut).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tail7W]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n49.eval _ = _; rw [e49 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n153.eval _ = _; rw [e153 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n163.eval _ = _; rw [e163 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n173.eval _ = _; rw [e173 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n183.eval _ = _; rw [e183 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n194.eval _ = _; rw [e194 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n204.eval _ = _; rw [e204 h]; ring_nf, rfl⟩


/-- **A 16-bit three-input kernel with all inputs strided, for every launch satisfying `T16SLaunch`.**
Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output
row starts at byte `P = o + 2 q so`, its input rows at `A = a + 2 q sa`, `B = b + 2 q sb` and
`C = e + 2 q se`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` ends holding `ht`
   of input elements `8 r + 2 j` (at `A + 2 (8 r + 2 j) ssa`, `B + 2 (8 r + 2 j) ssb` and
   `C + 2 (8 r + 2 j) sse`) and `8 r + 2 j + 1`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the input elements at `A + 2 (8 r + j) ssa`, `B + 2 (8 r + j) ssb` and
   `C + 2 (8 r + j) sse`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `T16SLaunch` (launch shape, parameter values, the output aligned, no overflow, output
apart from all three inputs' rows); the initial memory's cells are disjoint, at most 8 bytes, and fit
their width. -/
theorem ternss_b16_symbolic (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (hexSpec ht (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
          (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + 2 * j) * sse))
          (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))
          (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + 2 * j + 1) * sse))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut (Sh.AS (SH c i) a sa + 2 * ((8 * (SH c i).r + j) * ssa))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))
          (Sh.AS (SH c i) e se + 2 * ((8 * (SH c i).r + j) * sse))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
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
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW ut ht (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree sw.width u v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (preT hL c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW ut ht (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  -- the address of a work thread's write runs
  have runs : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envI3 (SH c i) a sa ssa b sb ssb e se sse) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i htT hn j hj => ?_, fun c i htT hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i htT
    obtain ⟨sw, hm, hg, hw, ha, hv'⟩ := vecW_get (a := a) (sa := sa) (ssa := ssa) (b := b) (sb := sb) (ssb := ssb) (e := e) (se := se) (sse := sse) hW hj
    have hp := ptrFacts hW; have hr := rFacts hW
    have hmem : sw ∈ thW ut ht (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_pos (by have : (SH c i).n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv', vecVal_spec hH hL M₀ c i hW (preS3 hL c i htT) hj]; exact hu
  · have hW := preW hL c i htT
    have hp := ptrFacts hW; have hr := rFacts hW
    have hnn : (SH c i).n = n := rfl
    have hlen : j < tailLen (SH c i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv'⟩ := tailW_get (a := a) (sa := sa) (ssa := ssa) (b := b) (sb := sb) (ssb := ssb) (e := e) (se := se) (sse := sse) hW hlen (by omega)
    have hmem : sw ∈ thW ut ht (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_neg (by omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv', tailVal_spec hU hL M₀ c i hW (preS3 hL c i htT) (by omega)]; exact hu
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
    obtain ⟨htT, l, u, _, wb⟩ := write_range hL M₀ c i hsw hry
    have rb := rowBounds hL c i htT
    have hr := rFacts (preW hL c i htT)
    have hWW : (SH c i).W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbor, the cell being `ht`
of input elements `2 (k / 2)` and `2 (k / 2) + 1` of all three inputs (element `m` at
`a + 2 q sa + 2 m ssa`, `b + 2 q sb + 2 m ssb` and `e + 2 q se + 2 m sse`); in the tail window it is
the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of input element `k` of each. -/
theorem ternss_b16_every_element (hP : PathsOk bd ut ht) (hU : TCongr 𝕜 ut) (hH : HCongr 𝕜 ht)
    (hL : T16SLaunch L G a b e o n W T p44 sa sb se so ssa ssb sse) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (hexSpec ht (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * sse))
          (a + 2 * ((q : ℤ) * sa) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ssa)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb))
          (e + 2 * ((q : ℤ) * se) + 2 * ((k : ℤ) * sse))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := ternss_b16_symbolic hP hU hH hL M₀ hdisj hle8 hfit regs hrun hfin
  have hW1 := hL.W1
  have hk8 : ((k / 8 : ℕ) : ℤ) < W := by have : (k : ℤ) < 8 * W := by omega
                                         omega
  set t : ℕ := q * W.toNat + k / 8 with ht
  have htW : (t : ℤ) = q * W + (k / 8 : ℕ) := by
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
  have hst : (SH c i).t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH c i).q = q := by
    show (SH c i).t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hk8,
      zero_add]
  have hsr : (SH c i).r = (k / 8 : ℕ) := by
    show (SH c i).t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH c i).P = o + 2 * ((q : ℤ) * so) := by show o + 2 * ((SH c i).q * so) = _; rw [hsq]
  have hA : Sh.AS (SH c i) a sa = a + 2 * ((q : ℤ) * sa) := by show a + 2 * ((SH c i).q * sa) = _; rw [hsq]
  have hB' : Sh.AS (SH c i) b sb = b + 2 * ((q : ℤ) * sb) := by show b + 2 * ((SH c i).q * sb) = _; rw [hsq]
  have hC' : Sh.AS (SH c i) e se = e + 2 * ((q : ℤ) * se) := by show e + 2 * ((SH c i).q * se) = _; rw [hsq]
  have htT : (SH c i).t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hj : (k % 8) / 2 < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) ((k % 8) / 2) hj
    have hoff : 16 * (SH c i).r + 4 * (((k % 8) / 2 : ℕ) : ℤ) = 4 * ((k / 2 : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    have hi1 : 8 * (SH c i).r + 2 * (((k % 8) / 2 : ℕ) : ℤ) = ((2 * (k / 2 : ℕ) : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    have hi2 : 8 * (SH c i).r + 2 * (((k % 8) / 2 : ℕ) : ℤ) + 1 = ((2 * (k / 2 : ℕ) : ℕ) : ℤ) + 1 := by
      rw [hi1]
    rw [add_assoc, hoff, hP] at hrd
    rw [hi2, hi1, hA, hB', hC'] at hag
    push_cast at hag ⊢
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 8)
      (by rw [hsr]; push_cast; omega)
    have hoff : 16 * (SH c i).r + 2 * ((k % 8 : ℕ) : ℤ) = 2 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    have hidx : 8 * (SH c i).r + ((k % 8 : ℕ) : ℤ) = (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [hidx, hA, hB', hC'] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.T16S

#print axioms Sol.T16S.ternss_b16_symbolic
#print axioms Sol.T16S.ternss_b16_every_element
