import Sol.F32WSound
import Sol.F32TTheorem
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
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun t_eq paramOk width_pos env0 const_ev cell32 lo64 hi64 cell32_congr lo64_congr hi64_congr
  elem64 elem64_lo elem64_hi)
open Sol.F32T (TCongr)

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

def cell8 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w8) x

theorem prmt_congr' {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c a' b' c' : SymTerm}
    (h1 : a.evalVal env M = a'.evalVal env' M) (h2 : b.evalVal env M = b'.evalVal env' M)
    (h3 : c.evalVal env M = c'.evalVal env' M) :
    (SymTerm.app3 .prmt a b c).evalVal env M = (SymTerm.app3 .prmt a' b' c').evalVal env' M := by
  simp only [SymTerm.evalVal, h1, h2, h3]

theorem cell8_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (cell8 x).evalVal env M = (cell8 y).evalVal env' M := by
  simp only [cell8, SymTerm.evalVal, h]

macro "wcongr" : tactic => `(tactic| (
  intro env env' M x y z x' y' z' hx hy hz
  repeat (first
    | exact hx
    | exact hy
    | exact hz
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | apply Sol.F32W.prmt_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))

theorem utV_congr (sel : ℤ) : TCongr 𝕜 (utV sel) := by unfold utV; wcongr
theorem utT_congr : TCongr 𝕜 utT := by unfold utT; wcongr

theorem vecVals_eq : vecVals = [utV 30576 (cell32 n50) (lo64 n60) (lo64 n69), utV 30577 (cell32 n50) (hi64 n60) (hi64 n69),
    utV 30578 (cell32 n50) (lo64 n79) (lo64 n80), utV 30579 (cell32 n50) (hi64 n79) (hi64 n80)] := rfl

theorem tailVals_eq : tailVals = [utT (cell8 n50) (cell32 n60) (cell32 n69), utT (cell8 n99) (cell32 n100) (cell32 n101),
    utT (cell8 n103) (cell32 n79) (cell32 n80), utT (cell8 n105) (cell32 n106) (cell32 n107)] := rfl

/-- The tail's leftover guards: each is the negated comparison with 0 of a condition byte at `A`. -/
def gTerm (A : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (cell8 A)) (.const 0))

theorem tailG_eq : tailG = [gTerm n50, gTerm n99, gTerm n103, gTerm n105] := rfl

/-- A leftover guard has a truth value where its condition byte is an integer. -/
theorem gTerm_bool {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {A : SymTerm} {p z : ℤ}
    (hA : A.evalVal env M = some (.int p)) (hp : 0 ≤ p) (hM : M.load p.toNat .w8 = some (.int z)) :
    ∃ b : Bool, (gTerm A).evalVal env M = some (.int (if b then 1 else 0)) := by
  simp only [gTerm, cell8, SymTerm.evalVal, hA, Option.bind_eq_bind, Option.bind_some]
  simp [Fn1.evalVal, hp, hM, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval]
  by_cases hd : (2 : ℤ) ^ Width.w16.bits ∣ z % 2 ^ Width.w8.bits
  · left; simp [hd]
  · right; exact hd

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

theorem launchFits (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.cEnd; have := hL.xEnd; have := hL.yEnd; have := hL.oEnd
  have := hL.c0; have := hL.x0; have := hL.y0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1
  have := hL.W2; have := hL.n0; have := hL.n1; have := hL.p440; have := hL.p441
  have := hL.sc0; have := hL.sx0; have := hL.sy0; have := hL.so0; have := hL.sc1; have := hL.sx1
  have := hL.sy1; have := hL.so1
  have hcc : 0 ≤ (T / W) * sc := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hxx : 0 ≤ 4 * ((T / W) * sx) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hyy : 0 ≤ 4 * ((T / W) * sy) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 4 * ((T / W) * so) := by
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
    rcases h' with rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

theorem hstvAll (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes (SH cc i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hb p hp _ j hj
  rw [(thRes_spec (preT hL cc i)).2.2.2.1] at hb
  unfold thB at hb
  split_ifs at hb with h1 h2
  · cases hb
  · have hW := preW hL cc i (by have : (SH cc i).xy.T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rw [evalV hL M₀ cc i (e75 hW.1), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW.1; have hr := rFacts hW.1
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin E.ntid)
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

theorem hrsiAll (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun cc i => (thRes (SH cc i)).writes)
      (fun cc i => readsFootprint (gridEnvV L E.ntid cc i) M₀ (thRes (SH cc i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁).1
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec (preT hL c₂ i₂)).2.2.1] at hsr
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
  have hA : (SH c₂ i₂).xy.A = x + 4 * ((SH c₂ i₂).xy.q * sx) := rfl
  have hB : (SH c₂ i₂).xy.B = y + 4 * ((SH c₂ i₂).xy.q * sy) := rfl
  have hWW : (SH c₂ i₂).xy.W = W := rfl
  have hW1 : (SH c₁ i₁).xy.W = W := rfl
  have hsepC := hL.sepC; have hsepX := hL.sepX; have hsepY := hL.sepY
  unfold InRows at hi
  rw [hC, hA, hB] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi | hi <;> omega
  refine ⟨by omega, fun z cl hz hov => ?_⟩
  have h8 := hle8 z cl hz
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega

theorem honeAll (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun cc i => (thRes (SH cc i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩

/-- The tail's leftover guards have truth values where the condition's bytes are integers. -/
theorem hiteAll (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hcond : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      4 * (SH cc i).xy.r + j < n → ∃ z, M₀.load ((SH cc i).Cr + 4 * (SH cc i).xy.r + j).toNat .w8 = some (.int z))
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ g ∈ (thRes (SH cc i)).iteGuards,
      ∃ b : Bool, g.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int (if b then 1 else 0)) := by
  intro g hg
  rw [(thRes_spec (preT hL cc i)).2.2.2.2] at hg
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
    have hj4 : j < 4 := by simp [tailG] at hj; omega
    have hjl : j < tailLen (SH cc i) := by simp at hj; omega
    have hjn : 4 * (SH cc i).xy.r + j < n := by unfold tailLen at hjl; omega
    obtain ⟨z, hz⟩ := hcond cc i ht j hjn
    interval_cases j
    · exact gTerm_bool (evalV hL M₀ cc i (e50 hW.1 hW.2)) (by omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e99 hW.1 hW.2)) (by omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e103 hW.1 hW.2)) (by omega) (by simpa using hz)
    · exact gTerm_bool (evalV hL M₀ cc i (e105 hW.1 hW.2)) (by omega) (by simpa using hz)

/-- The spec for an output element in a full window: byte `sel - 0x7770` of the 32-bit condition word at
`C` chooses between the fp32 input elements at `X` and `Y`, read as halves of the 64-bit words that
hold them. -/
def vecSpec (sel C X Y : ℤ) : SymTerm := utV sel (cell32 (.const C)) (elem64 X) (elem64 Y)
/-- The spec for an output element in a tail window: the condition byte at `Cb` chooses between the
32-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell32 (.const X)) (cell32 (.const Y))

theorem vecVal_spec (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWW (SH cc i)) {j : ℕ} (hj : j < 4) :
    (vecVals.getD j n10).evalVal (gridEnvV L E.ntid cc i) M₀ =
      (vecSpec (30576 + (j : ℤ)) ((SH cc i).Cr + 4 * (SH cc i).xy.r)
        ((SH cc i).xy.A + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
        ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  have hp := ptrFacts hW.1
  rw [vecVals_eq]
  interval_cases j
  · simp only [vecSpec, List.getD_cons_zero]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    rw [show (30576 : ℤ) + ((0 : ℕ) : ℤ) = 30576 by norm_num]
    apply utV_congr
    · apply cell32_congr; rw [evalV hL M₀ cc i (e50 hW.1 hW.2), const_ev]
    · apply lo64_congr; rw [evalV hL M₀ cc i (e60 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply lo64_congr; rw [evalV hL M₀ cc i (e69 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    rw [show (30576 : ℤ) + ((1 : ℕ) : ℤ) = 30577 by norm_num]
    apply utV_congr
    · apply cell32_congr; rw [evalV hL M₀ cc i (e50 hW.1 hW.2), const_ev]
    · apply hi64_congr; rw [evalV hL M₀ cc i (e60 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply hi64_congr; rw [evalV hL M₀ cc i (e69 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    rw [show (30576 : ℤ) + ((2 : ℕ) : ℤ) = 30578 by norm_num]
    apply utV_congr
    · apply cell32_congr; rw [evalV hL M₀ cc i (e50 hW.1 hW.2), const_ev]
    · apply lo64_congr; rw [evalV hL M₀ cc i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply lo64_congr; rw [evalV hL M₀ cc i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec, List.getD_cons_succ, List.getD_cons_zero]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    rw [show (30576 : ℤ) + ((3 : ℕ) : ℤ) = 30579 by norm_num]
    apply utV_congr
    · apply cell32_congr; rw [evalV hL M₀ cc i (e50 hW.1 hW.2), const_ev]
    · apply hi64_congr; rw [evalV hL M₀ cc i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply hi64_congr; rw [evalV hL M₀ cc i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWW (SH cc i)) {j : ℕ} (hj : j < 4) :
    (tailVals.getD j n10).evalVal (gridEnvV L E.ntid cc i) M₀ =
      (tailSpec ((SH cc i).Cr + 4 * (SH cc i).xy.r + (j : ℤ))
        ((SH cc i).xy.A + 16 * (SH cc i).xy.r + 4 * (j : ℤ))
        ((SH cc i).xy.B + 16 * (SH cc i).xy.r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  rw [tailVals_eq]
  interval_cases j
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e50 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e60 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e69 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e99 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e100 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e101 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e103 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e79 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e80 hW.1), const_ev]; congr 2; try (push_cast; ring)
  · apply utT_congr
    · apply cell8_congr; rw [evalV hL M₀ cc i (e105 hW.1 hW.2), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e106 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell32_congr; rw [evalV hL M₀ cc i (e107 hW.1), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {S : ShW} (h : PreW S.xy) {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 4 * (j : ℤ)) ∧
      sw.val = vecVals.getD j n10 := by
  have hmem : vecW[j]'(by simp [vecW]; omega) ∈ vecW := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n75.eval _ = _; rw [e75 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n76.eval _ = _; rw [e76 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n77.eval _ = _; rw [e77 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n78.eval _ = _; rw [e78 h]; ring_nf, rfl⟩

theorem tailW_get {S : ShW} (h : PreW S.xy) {m j : ℕ} (hj : j < m) (hj7 : j < 4) : ∃ sw ∈ tailW.take m,
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 4 * (j : ℤ)) ∧
      sw.val = tailVals.getD j n10 := by
  have hmem : tailW[j]'(by simp [tailW]; omega) ∈ tailW.take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n72.eval _ = _; rw [e72 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n98.eval _ = _; rw [e98 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n102.eval _ = _; rw [e102 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n104.eval _ = _; rw [e104 h]; ring_nf, rfl⟩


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
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite 36) (fun cc i => mkDec (thTbl (SH cc i))) (fun cc i => thRes (SH cc i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) chk_nc
    (fun cc i => regMap hL M₀ cc i)
    (fun cc i => mkDec_sound (thTbl_sound hL M₀ cc i))
    (fun cc i => (thRes_spec (preT hL cc i)).1)
    (fun cc i a w _ v hv => hfit a w v hv)
    (hstvAll hL M₀)
    (fun cc i g hg => hiteAll hL M₀ hcond cc i g hg)
    regs hdisj hle8 (hrsiAll hL M₀ hle8) (honeAll hL M₀)
    (fun cc i sw hsw => by
      rw [(thRes_spec (preT hL cc i)).2.1] at hsw
      have := thW_width hsw; omega)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  have cell : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW (SH cc i) →
      ∀ z : ℕ, sw.RunsAt (gridEnvV L E.ntid cc i) M₀ z → ∃ v, g_f.global.rd z = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid cc i) M₀ = some u → Val.Agree sw.width u v := by
    intro cc i sw hsw z hz
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals cc i sw z (by show sw ∈ (thRes (SH cc i)).writes; rw [(thRes_spec (preT hL cc i)).2.1]; exact hsw) hz
    have hsw'' : sw' ∈ thW (SH c' i') := by
      have := hsw'; rwa [(thRes_spec (preT hL c' i')).2.1] at this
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
    rw [(thRes_spec (preT hL cc i)).2.1] at hsw
    obtain ⟨ht, l, u, _, wb⟩ := write_range hL M₀ cc i hsw hry
    have rb := rowBounds hL cc i ht
    have hr := rFacts (preW hL cc i ht).1
    have hWW : (SH cc i).xy.W = W := rfl
    have key : (z' : ℤ) + sw.width.bytes + 8 ≤ z ∨ (z : ℤ) + 8 ≤ z' := by omega
    refine ⟨by omega, by omega, fun w cl hw hov => ?_⟩
    have h8 := hle8 w cl hw
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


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
  have hW1 := hL.W1
  have hcondS : ∀ (cc : Fin L.nctaid.size) (i : Fin E.ntid), (SH cc i).xy.t < T → ∀ j : ℕ,
      4 * (SH cc i).xy.r + j < n →
        ∃ z, M₀.load ((SH cc i).Cr + 4 * (SH cc i).xy.r + j).toNat .w8 = some (.int z) := by
    intro cc i ht j hj
    have hqq := qW (preT hL cc i)
    have hr := rFacts (preW hL cc i ht).1
    have hq0 : 0 ≤ (SH cc i).xy.q := hqq.1
    have hqR : (SH cc i).xy.q < R := by
      have htT : (SH cc i).xy.t < (R : ℤ) * W := by rw [← hT]; exact ht
      have hWW : (SH cc i).xy.W = W := rfl
      show (SH cc i).xy.t / (SH cc i).xy.W < R
      rw [hWW]; exact Int.ediv_lt_of_lt_mul (by omega) (by linarith)
    obtain ⟨z, hz⟩ := hcond (SH cc i).xy.q.toNat ((4 * (SH cc i).xy.r + j).toNat) (by omega) (by omega)
    refine ⟨z, ?_⟩
    have hCr : (SH cc i).Cr = c + (SH cc i).xy.q * sc := rfl
    rw [hCr]
    rw [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg (by omega)] at hz
    rw [show c + (SH cc i).xy.q * sc + 4 * (SH cc i).xy.r + (j : ℤ) =
      c + (SH cc i).xy.q * sc + (4 * (SH cc i).xy.r + j) by ring]
    exact hz
  obtain ⟨hvec, htail, -⟩ := where_f32_symbolic hL M₀ hdisj hle8 hfit hcondS regs hrun hfin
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
  let cc : Fin L.nctaid.size := ⟨t / 256, by rw [hsize]; omega⟩
  let i : Fin E.ntid := ⟨t % 256, by show _ < 256; omega⟩
  have hst : (SH cc i).xy.t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH cc i).xy.q = q := by
    show (SH cc i).xy.t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hk8,
      zero_add]
  have hsr : (SH cc i).xy.r = (k / 4 : ℕ) := by
    show (SH cc i).xy.t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH cc i).xy.P = o + 4 * ((q : ℤ) * so) := by show o + 4 * ((SH cc i).xy.q * so) = _; rw [hsq]
  have hA : (SH cc i).xy.A = x + 4 * ((q : ℤ) * sx) := by show x + 4 * ((SH cc i).xy.q * sx) = _; rw [hsq]
  have hB : (SH cc i).xy.B = y + 4 * ((q : ℤ) * sy) := by show y + 4 * ((SH cc i).xy.q * sy) = _; rw [hsq]
  have hC : (SH cc i).Cr = c + (q : ℤ) * sc := by show c + (SH cc i).xy.q * sc = _; rw [hsq]
  have htT : (SH cc i).xy.t < T := by rw [hst, hT]; exact htR
  have hoff : 16 * (SH cc i).xy.r + 4 * ((k % 4 : ℕ) : ℤ) = 4 * (k : ℤ) := by
    rw [hsr]; push_cast; omega
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨v, hrd, hag⟩ := hvec cc i htT (by rw [hsr]; exact_mod_cast hn) (k % 4) (by omega)
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, hoff, hA, hB, hC, hsr] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail cc i htT (by rw [hsr]; exact_mod_cast hn) (k % 4)
      (by rw [hsr]; push_cast; omega)
    have hoffC : 4 * (SH cc i).xy.r + ((k % 4 : ℕ) : ℤ) = (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, add_assoc, hoff, hoffC, hA, hB, hC] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.F32W

#print axioms Sol.F32W.where_f32_symbolic
#print axioms Sol.F32W.where_f32_every_element
