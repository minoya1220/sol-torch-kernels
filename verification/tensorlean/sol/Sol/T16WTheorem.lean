import Sol.T16WSound
import Sol.T16Theorem
import Sol.F32WTheorem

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
open Sol.T16 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B Sh.C PreT PreW qW rFacts ptrFacts ptrFactsC paramOk width_pos
  env0 const_ev cell32 cell16 cell32_congr cell16_congr)
open Sol.F32 (mkDec mkDec_sound checkRun of_checkRun t_eq)
open Sol.F32W (trunc16 utV utT cell8 cell8_congr utV_congr utT_congr gTerm gTerm_bool)
open Sol.F32T (TCongr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A full window's stored 32-bit cell: its low element is the choice by condition byte `s0 - 0x7770`
of the word `cw` between the low halves of the input cells `xw` and `yw`, its high element the choice by
byte `s1 - 0x7770` between their high halves. -/
def vtW (s0 s1 : ℤ) (cw xw yw : SymTerm) : SymTerm :=
  .app2 (.packD .b32) (utV s0 cw (.app1 (.lo .b32) xw) (.app1 (.lo .b32) yw))
    (utV s1 cw (.app1 (.hi .b32) xw) (.app1 (.hi .b32) yw))

theorem vtW_congr (s0 s1 : ℤ) : TCongr 𝕜 (vtW s0 s1) := by unfold vtW utV; wcongr

theorem vecVals_eq : vecVals = [vtW 30576 30577 (cell32 n52) (cell32 n62) (cell32 n71),
    vtW 30578 30579 (cell32 n52) (cell32 n84) (cell32 n87), vtW 30576 30577 (cell32 n83) (cell32 n85) (cell32 n88),
    vtW 30578 30579 (cell32 n83) (cell32 n86) (cell32 n89)] := rfl

theorem tailVals_eq : tailVals = [utT (cell8 n52) (cell16 n62) (cell16 n71), utT (cell8 n130) (cell16 n131) (cell16 n132),
    utT (cell8 n134) (cell16 n84) (cell16 n87), utT (cell8 n136) (cell16 n137) (cell16 n138),
    utT (cell8 n83) (cell16 n85) (cell16 n88), utT (cell8 n142) (cell16 n143) (cell16 n144),
    utT (cell8 n146) (cell16 n86) (cell16 n89), utT (cell8 n148) (cell16 n149) (cell16 n150)] := rfl

theorem tailG_eq : tailG = [gTerm n52, gTerm n130, gTerm n134, gTerm n136, gTerm n83, gTerm n142, gTerm n146,
    gTerm n148] := rfl

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

theorem launchFits (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.cEnd; have := hL.xEnd; have := hL.yEnd; have := hL.oEnd
  have := hL.c0; have := hL.x0; have := hL.y0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1
  have := hL.W2; have := hL.n0; have := hL.n1; have := hL.p440; have := hL.p441
  have := hL.sc0; have := hL.sx0; have := hL.sy0; have := hL.so0; have := hL.sc1; have := hL.sx1
  have := hL.sy1; have := hL.so1
  have hcc : 0 ≤ (T / W) * sc := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hxx : 0 ≤ 2 * ((T / W) * sx) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hyy : 0 ≤ 2 * ((T / W) * sy) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 2 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pc (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.px (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.py (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psc (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psx (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psy (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)

theorem thW_width {S : ShW} {sw : SymGlobalWrite} (h : sw ∈ thW S) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

theorem hstvAll {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes b (SH cc i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hbb p hp _ j hj
  rw [(thRes_spec hb (preT hL cc i)).2.2.2.1] at hbb
  unfold thB at hbb
  split_ifs at hbb with h1 h2
  · cases hbb
  · have hW := preW hL cc i (by have : (SH cc i).xy.T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hbb
    subst hbb
    rw [evalV hL M₀ cc i (e77 hW.1), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW.1; have hr := rFacts hW.1
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hbb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH cc i).xy.t < T) :
    (SH cc i).xy.q * so ≤ (T / W) * so ∧ (SH cc i).xy.q * sc ≤ (T / W) * sc ∧
      (SH cc i).xy.q * sx ≤ (T / W) * sx ∧ (SH cc i).xy.q * sy ≤ (T / W) * sy ∧
      0 ≤ (SH cc i).xy.q * so ∧ 0 ≤ (SH cc i).xy.q * sc ∧ 0 ≤ (SH cc i).xy.q * sx ∧ 0 ≤ (SH cc i).xy.q * sy := by
  have hq := qW (preT hL cc i)
  have hqle : (SH cc i).xy.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sc0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sx0, Int.mul_le_mul_of_nonneg_right hqle hL.sy0,
    Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sc0, Int.mul_nonneg hq.1 hL.sx0,
    Int.mul_nonneg hq.1 hL.sy0⟩

theorem hrsiAll {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun cc i => (thRes b (SH cc i)).writes)
      (fun cc i => readsFootprint (gridEnvV L E.ntid cc i) M₀ (thRes b (SH cc i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hb (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁).1
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hb (preT hL c₂ i₂)).2.2.1] at hsr
  have hin : ∃ z, sr.addr.eval (envIW (SH c₂ i₂)) = some z ∧ InRows (SH c₂ i₂) z sr.width ∧
      (SH c₂ i₂).xy.t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).xy.T = T := rfl; omega)
      obtain ⟨z, hz, hi⟩ := vecR_mem hW hsr
      exact ⟨z, hz, hi, by have : (SH c₂ i₂).xy.T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).xy.T = T := rfl; omega)
      obtain ⟨z, hz, hi⟩ := tailR_mem hW hsr
      exact ⟨z, hz, hi, by have : (SH c₂ i₂).xy.T = T := rfl; omega⟩
  obtain ⟨z, hz, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hz, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂).1
  have hC : (SH c₂ i₂).Cr = c + (SH c₂ i₂).xy.q * sc := rfl
  have hB : (SH c₂ i₂).xy.B = x + 2 * ((SH c₂ i₂).xy.q * sx) := rfl
  have hCC : (SH c₂ i₂).xy.C = y + 2 * ((SH c₂ i₂).xy.q * sy) := rfl
  have hWW : (SH c₂ i₂).xy.W = W := rfl
  have hW1 : (SH c₁ i₁).xy.W = W := rfl
  have hsepC := hL.sepC; have hsepX := hL.sepX; have hsepY := hL.sepY
  unfold InRows at hi
  rw [hC, hB, hCC] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi | hi <;> omega
  refine ⟨by omega, fun z cl hz hov => ?_⟩
  have h8 := hle8 z cl hz
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega

theorem honeAll {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun cc i => (thRes b (SH cc i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hb (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hb (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩

/-- The tail's leftover guards have truth values where the condition's bytes are integers. -/
theorem hiteAll {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hcond : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      8 * (SH cc i).xy.r + j < n → ∃ z, M₀.load ((SH cc i).Cr + 8 * (SH cc i).xy.r + j).toNat .w8 = some (.int z))
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ g ∈ (thRes b (SH cc i)).iteGuards,
      ∃ bb : Bool, g.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int (if bb then 1 else 0)) := by
  intro g hg
  rw [(thRes_spec hb (preT hL cc i)).2.2.2.2] at hg
  unfold thG at hg
  split_ifs at hg with h1 h2
  · cases hg
  · cases hg
  · have ht : (SH cc i).xy.t < T := by have : (SH cc i).xy.T = T := rfl; omega
    have hW := preW hL cc i ht
    have hr := rFacts hW.1; have hq := qW hW.1.toPreT
    have hqs : 0 ≤ (SH cc i).xy.q * sc := Int.mul_nonneg hq.1 hL.sc0
    have hc0 := hL.c0
    have hCr : (SH cc i).Cr = c + (SH cc i).xy.q * sc := rfl
    have hnn : (SH cc i).xy.n = n := rfl
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hg
    have hj8 : j < 8 := by simp [tailG] at hj; omega
    have hjl : j < tailLen (SH cc i) := by simp at hj; omega
    have hjn : 8 * (SH cc i).xy.r + j < n := by unfold tailLen at hjl; omega
    obtain ⟨z, hz⟩ := hcond cc i ht j hjn
    interval_cases j
    · exact gTerm_bool (evalV hL M₀ cc i (e52 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e130 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e134 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e136 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e83 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e142 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e146 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e148 hW.1 hW.2)) (by unfold ShW.Cr at *; omega) (by simpa using hz)

/-- The spec for a full window's 32-bit output cell: with `s = 0x7770 + 2 h`, bytes `2 h` and `2 h + 1`
of the condition's 32-bit word at `Cw` choose, for its low and high 16-bit elements, between the
halves of the input cells at `X` and `Y`. -/
def vecSpec (s Cw X Y : ℤ) : SymTerm := vtW s (s + 1) (cell32 (.const Cw)) (cell32 (.const X)) (cell32 (.const Y))
/-- The spec for a tail window's 16-bit output element: the condition byte at `Cb` chooses between the
16-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell16 (.const X)) (cell16 (.const Y))

theorem vecVal_spec (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWW (SH cc i)) {j : ℕ} (hj : j < 4) :
    (vecVals.getD j n10).evalVal (gridEnvV L E.ntid cc i) M₀ =
      (vecSpec (30576 + 2 * ((j % 2 : ℕ) : ℤ)) ((SH cc i).Cr + 8 * (SH cc i).xy.r + 4 * ((j / 2 : ℕ) : ℤ))
        ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
        ((SH cc i).xy.C + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  rw [vecVals_eq]
  interval_cases j
  · rw [show (30576 : ℤ) + 2 * ((0 % 2 : ℕ) : ℤ) = 30576 by norm_num]
    simp only [vecSpec, List.getD_cons_zero]
    rw [show (30576 : ℤ) + 1 = 30577 by norm_num]
    apply vtW_congr <;> apply cell32_congr
    · rw [evalV hL M₀ cc i (e52 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e62 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e71 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · rw [show (30576 : ℤ) + 2 * ((1 % 2 : ℕ) : ℤ) = 30578 by norm_num]
    simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]
    rw [show (30578 : ℤ) + 1 = 30579 by norm_num]
    apply vtW_congr <;> apply cell32_congr
    · rw [evalV hL M₀ cc i (e52 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e84 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e87 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · rw [show (30576 : ℤ) + 2 * ((2 % 2 : ℕ) : ℤ) = 30576 by norm_num]
    simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]
    rw [show (30576 : ℤ) + 1 = 30577 by norm_num]
    apply vtW_congr <;> apply cell32_congr
    · rw [evalV hL M₀ cc i (e83 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e85 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e88 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · rw [show (30576 : ℤ) + 2 * ((3 % 2 : ℕ) : ℤ) = 30578 by norm_num]
    simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]
    rw [show (30578 : ℤ) + 1 = 30579 by norm_num]
    apply vtW_congr <;> apply cell32_congr
    · rw [evalV hL M₀ cc i (e83 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e86 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ cc i (e89 hW.1), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWW (SH cc i)) {j : ℕ} (hj : j < 8) :
    (tailVals.getD j n10).evalVal (gridEnvV L E.ntid cc i) M₀ =
      (tailSpec ((SH cc i).Cr + 8 * (SH cc i).xy.r + (j : ℤ))
        ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 2 * (j : ℤ))
        ((SH cc i).xy.C + 16 * (SH cc i).xy.r + 2 * (j : ℤ))).evalVal env0 M₀ := by
  rw [tailVals_eq]
  interval_cases j
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e52 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e62 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e71 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e130 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e131 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e132 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e134 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e84 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e87 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e136 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e137 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e138 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e83 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e85 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e88 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e142 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e143 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e144 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e146 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e86 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e89 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e148 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e149 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ cc i (e150 hW.1), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {S : ShW} (h : PreW S.xy) {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 4 * (j : ℤ)) ∧
      sw.val = vecVals.getD j n10 := by
  have hmem : vecW[j]'(by simp [vecW]; omega) ∈ vecW := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n77.eval _ = _; rw [e77 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n79.eval _ = _; rw [e79 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n80.eval _ = _; rw [e80 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n82.eval _ = _; rw [e82 h]; ring_nf, rfl⟩

theorem tailW_get {S : ShW} (h : PreW S.xy) {m j : ℕ} (hj : j < m) (hj7 : j < 8) : ∃ sw ∈ tailW.take m,
    sw.guard = .const 1 ∧ sw.width = .w16 ∧ sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 2 * (j : ℤ)) ∧
      sw.val = tailVals.getD j n10 := by
  have hmem : tailW[j]'(by simp [tailW]; omega) ∈ tailW.take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n74.eval _ = _; rw [e74 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n129.eval _ = _; rw [e129 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n133.eval _ = _; rw [e133 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n135.eval _ = _; rw [e135 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n139.eval _ = _; rw [e139 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n141.eval _ = _; rw [e141 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n145.eval _ = _; rw [e145 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n147.eval _ = _; rw [e147 h]; ring_nf, rfl⟩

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
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := b)
    (fun _ _ => nzRewrite 36) (fun cc i => mkDec (thTbl (SH cc i))) (fun cc i => thRes b (SH cc i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) (chk_nc b hb)
    (fun cc i => regMap hL M₀ cc i)
    (fun cc i => mkDec_sound (thTbl_sound hL M₀ cc i))
    (fun cc i => (thRes_spec hb (preT hL cc i)).1)
    (fun cc i a w _ v hv => hfit a w v hv)
    (hstvAll hb hL M₀)
    (fun cc i g hg => hiteAll hb hL M₀ hcond cc i g hg)
    regs hdisj hle8 (hrsiAll hb hL M₀ hle8) (honeAll hb hL M₀)
    (fun cc i sw hsw => by
      rw [(thRes_spec hb (preT hL cc i)).2.1] at hsw
      have := thW_width hsw; omega)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  have cell : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW (SH cc i) →
      ∀ z : ℕ, sw.RunsAt (gridEnvV L E.ntid cc i) M₀ z → ∃ v, g_f.global.rd z = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid cc i) M₀ = some u → Val.Agree sw.width u v := by
    intro cc i sw hsw z hz
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals cc i sw z (by show sw ∈ (thRes b (SH cc i)).writes; rw [(thRes_spec hb (preT hL cc i)).2.1]; exact hsw) hz
    have hsw'' : sw' ∈ thW (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hb (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ cc i hsw hz c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  have runs : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envIW (SH cc i)) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid cc i) M₀ z.toNat := by
    intro cc i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ cc i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun cc i ht hn j hj => ?_, fun cc i ht hn j hj => ?_, fun z hz => hframe z ?_⟩
  · have hW := preW hL cc i ht
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := vecW_get hW.1 hj
    have hp := ptrFacts hW.1; have hr := rFacts hW.1
    have hmem : sw ∈ thW (SH cc i) := by
      unfold thW; rw [if_neg (by have : (SH cc i).xy.T = T := rfl; omega), if_pos (by have : (SH cc i).xy.n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell cc i sw hmem _ (runs cc i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, vecVal_spec hL M₀ cc i hW hj]; exact hu
  · have hW := preW hL cc i ht
    have hp := ptrFacts hW.1; have hr := rFacts hW.1
    have hnn : (SH cc i).xy.n = n := rfl
    have hlen : j < tailLen (SH cc i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := tailW_get hW.1 hlen (by omega)
    have hmem : sw ∈ thW (SH cc i) := by
      unfold thW; rw [if_neg (by have : (SH cc i).xy.T = T := rfl; omega), if_neg (by omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell cc i sw hmem _ (runs cc i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, tailVal_spec hL M₀ cc i hW (by omega)]; exact hu
  · intro cc i sw z' hsw hry
    dsimp only at hsw
    rw [(thRes_spec hb (preT hL cc i)).2.1] at hsw
    obtain ⟨ht, l, u, _, wb⟩ := write_range hL M₀ cc i hsw hry
    have rb := rowBounds hL cc i ht
    have hr := rFacts (preW hL cc i ht).1
    have hWW : (SH cc i).xy.W = W := rfl
    have key : (z' : ℤ) + sw.width.bytes + 8 ≤ z ∨ (z : ℤ) + 8 ≤ z' := by omega
    refine ⟨by omega, by omega, fun w cl hw hov => ?_⟩
    have h8 := hle8 w cl hw
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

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
  have hW1 := hL.W1
  have hcondS : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      8 * (SH cc i).xy.r + j < n →
        ∃ z, M₀.load ((SH cc i).Cr + 8 * (SH cc i).xy.r + j).toNat .w8 = some (.int z) := by
    intro cc i ht j hj
    have hqq := qW (preT hL cc i)
    have hr := rFacts (preW hL cc i ht).1
    have hq0 : 0 ≤ (SH cc i).xy.q := hqq.1
    have hqR : (SH cc i).xy.q < R := by
      have htT : (SH cc i).xy.t < (R : ℤ) * W := by rw [← hT]; exact ht
      have hWW : (SH cc i).xy.W = W := rfl
      show (SH cc i).xy.t / (SH cc i).xy.W < R
      rw [hWW]; exact Int.ediv_lt_of_lt_mul (by omega) (by linarith)
    obtain ⟨z, hz⟩ := hcond (SH cc i).xy.q.toNat ((8 * (SH cc i).xy.r + j).toNat) (by omega) (by omega)
    refine ⟨z, ?_⟩
    have hCr : (SH cc i).Cr = c + (SH cc i).xy.q * sc := rfl
    rw [hCr]
    rw [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg (by omega)] at hz
    rw [show c + (SH cc i).xy.q * sc + 8 * (SH cc i).xy.r + (j : ℤ) =
      c + (SH cc i).xy.q * sc + (8 * (SH cc i).xy.r + j) by ring]
    exact hz
  obtain ⟨hvec, htail, -⟩ := where16_symbolic hb hL M₀ hdisj hle8 hfit hcondS regs hrun hfin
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
  let cc : Fin L.nctaid.size := ⟨t / 256, by rw [hsize]; omega⟩
  let i : Fin E.ntid := ⟨t % 256, by show _ < 256; omega⟩
  have hst : (SH cc i).xy.t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH cc i).xy.q = q := by
    show (SH cc i).xy.t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hk8,
      zero_add]
  have hsr : (SH cc i).xy.r = (k / 8 : ℕ) := by
    show (SH cc i).xy.t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH cc i).xy.P = o + 2 * ((q : ℤ) * so) := by show o + 2 * ((SH cc i).xy.q * so) = _; rw [hsq]
  have hB : (SH cc i).xy.B = x + 2 * ((q : ℤ) * sx) := by show x + 2 * ((SH cc i).xy.q * sx) = _; rw [hsq]
  have hC : (SH cc i).xy.C = y + 2 * ((q : ℤ) * sy) := by show y + 2 * ((SH cc i).xy.q * sy) = _; rw [hsq]
  have hCr : (SH cc i).Cr = c + (q : ℤ) * sc := by show c + (SH cc i).xy.q * sc = _; rw [hsq]
  have htT : (SH cc i).xy.t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hj : (k % 8) / 2 < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := hvec cc i htT (by rw [hsr]; exact_mod_cast hn) ((k % 8) / 2) hj
    have eP : (SH cc i).xy.P + 16 * (SH cc i).xy.r + 4 * (((k % 8) / 2 : ℕ) : ℤ) =
        o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ) := by rw [hP, hsr]; push_cast; omega
    have eX : (SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (((k % 8) / 2 : ℕ) : ℤ) =
        x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ) := by rw [hB, hsr]; push_cast; omega
    have eY : (SH cc i).xy.C + 16 * (SH cc i).xy.r + 4 * (((k % 8) / 2 : ℕ) : ℤ) =
        y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ) := by rw [hC, hsr]; push_cast; omega
    have eW : (SH cc i).Cr + 8 * (SH cc i).xy.r + 4 * ((((k % 8) / 2) / 2 : ℕ) : ℤ) =
        c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ) := by rw [hCr, hsr]; push_cast; omega
    have eS : (((k % 8) / 2) % 2 : ℕ) = (k / 2) % 2 := by omega
    rw [eP] at hrd
    rw [eX, eY, eW, eS] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail cc i htT (by rw [hsr]; exact_mod_cast hn) (k % 8)
      (by rw [hsr]; push_cast; omega)
    have eP : (SH cc i).xy.P + 16 * (SH cc i).xy.r + 2 * ((k % 8 : ℕ) : ℤ) =
        o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ) := by rw [hP, hsr]; push_cast; omega
    have eX : (SH cc i).xy.B + 16 * (SH cc i).xy.r + 2 * ((k % 8 : ℕ) : ℤ) =
        x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ) := by rw [hB, hsr]; push_cast; omega
    have eY : (SH cc i).xy.C + 16 * (SH cc i).xy.r + 2 * ((k % 8 : ℕ) : ℤ) =
        y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ) := by rw [hC, hsr]; push_cast; omega
    have eW : (SH cc i).Cr + 8 * (SH cc i).xy.r + ((k % 8 : ℕ) : ℤ) = c + (q : ℤ) * sc + (k : ℤ) := by
      rw [hCr, hsr]; push_cast; omega
    rw [eP] at hrd
    rw [eX, eY, eW] at hag
    exact ⟨v, hrd, hag⟩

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
