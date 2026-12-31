import Sol.Tc.GemmPosG
import Sol.Tc.CtaTr
import Sol.Tc.ExecIndep
import Sol.Tc.MemWin

/-! # Barriers, commits and copies in the GEMM's trace

Facts of the places of each kind (barriers, commits, waits, copies), from the kernel-checked table
(`placesOK`, `stepsOK`): how the barrier phase `ph`, the commit count `cm` and the wait count `lw` change along the
trace, and what a barrier does to a warp (`perform_bar0`). The invariant over them is `Sol.Tc.GemmInvE.GInv`. -/

set_option linter.unusedSectionVars false

namespace Sol.Tc.GemmInvG

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.WarpBfly (ebind_ok eif_throw_ok)
open Sol.Tc.Gemm (body flat)
open Checks

variable [GK] [Checks]

/-! ## The places of each kind -/

theorem trCollOK_of {i : Instr} (h : trCollB i = true) : TrCollOK i := by
  unfold trCollB at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact .inl ⟨h.1, h.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    exact .inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact .inl h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hz⟩ := h
    exact .inr ⟨_, _, _, rfl, hz⟩
  · cases h

theorem collsOK_ok : collsOK = true := by decide +kernel

theorem body_tag : Sol.Tc.GemmPosG.stmtTagIsSeq body = true := by decide +kernel

/-- The copy at `q` is the latest to its chunk before place `k`. -/
def Latest (q k : Nat) : Prop := ∀ q' ∈ cpaPos, q < q' → q' < k → keyOf q' ≠ keyOf q

theorem ph7 {k : Nat} (hk : k ≤ nEnd) : (nT + 3) ≤ ph k ↔ (578 * nT + 701) ≤ k := by
  have := List.all_eq_true.mp ph7OK_ok k (List.mem_range.mpr (by omega))
  simpa using this

theorem step_at {k : Nat} (hk : k < nEnd) :
    cm (k + 1) = cm k + (if kdAt k = .commit then 1 else 0) ∧
    ph (k + 1) = ph k + (if kdAt k = .bar then 1 else 0) ∧
    lw (k + 1) = (match kdAt k with | .wait m => cm k - m | _ => lw k) ∧
    lw k ≤ cm k ∧ (kdAt k = .stvsh → k < 312) := by
  have h := List.all_eq_true.mp stepsOK_ok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun hs => h5.resolve_left (by simpa using hs)⟩

theorem bar_mem {p : Nat} (hp : p < nT + 4) : barsL.getD p 0 ∈ barsL := by
  have hl : barsL.length = nT + 4 := by have := nT_ge; simp [barsL]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

theorem instrsOK_ok : instrsOK = true := by decide +kernel

theorem ph_small {k : Nat} (hk : k ≤ 312) : ph k = 0 := by
  simp only [ph, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact fun b hb => by have := (bars_mem b hb).1; omega

theorem ph_bar {p : Nat} (hp : p < nT + 4) : ph (barsL.getD p 0 + 1) = p + 1 := (bars_at p hp).1

theorem bar_next {p : Nat} (hp : p + 1 < nT + 4) : barsL.getD p 0 + 1 ≤ barsL.getD (p + 1) 0 :=
  (bars_at p (by omega)).2.1 hp

theorem bar_le {p : Nat} (hp : p < nT + 4) : barsL.getD p 0 ≤ 578 * nT + 760 := (bars_at p hp).2.2.1

theorem kd_cpa {i : Instr} (h : kdOf i = .cpa) : ∃ d s n ss, i = .cpAsync d s n ss := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

/-! ## The barrier -/

/-- The GEMM's barrier: `bar.sync 0`. -/
def bid0 : BarId := ⟨0, by decide⟩

section Bar
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `bar.sync 0` for a warp: its lanes wait at barrier 0, and the warp joins the round. -/
theorem perform_bar0 {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {ths : List (Nat × Thread 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') (hI : q.2.instr = .bar true (.imm 0) none)
    (h : performCollective L ws sh = .ok (ths, sh')) :
    ths = ws.map (fun p => (p.1, { p.2.th with status := .atBar bid0 })) ∧
      sh' = { sh with bars := (upd sh.bars (L.rankOf q.1, bid0)
        ({ warps := (sh.bars (L.rankOf q.1, bid0)).warps ++ [q.1 / 32], count := none } : BarRound)) } := by
  subst hws
  unfold performCollective at h
  simp only [List.head?_cons] at h
  rw [hI] at h
  dsimp only at h
  obtain ⟨ops, hops, h⟩ := ebind_ok h
  -- the first lane's operands: barrier 0, no count
  rw [List.mapM_cons] at hops
  obtain ⟨o, ho, hops⟩ := ebind_ok hops
  obtain ⟨os, -, hops⟩ := ebind_ok hops
  simp only [hI, Thread.int?, Thread.eval] at ho
  simp [Option.mapM, pure, Except.pure, bind, Except.bind] at ho
  simp only [pure, Except.pure, Except.ok.injEq] at hops
  subst hops
  obtain ⟨_, h⟩ := eif_throw_ok h
  have hbid : q.2.barId? = some bid0 := by
    simp [Waiting.barId?, hI, Thread.int?, Thread.eval, bid0]
  rw [hbid] at h; dsimp only at h
  obtain ⟨_, h⟩ := eif_throw_ok h
  obtain ⟨_, h⟩ := eif_throw_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  subst ho
  exact ⟨by simp, by simp⟩

theorem barsOK_ok : barsOK = true := by decide +kernel

theorem bar_form {gi : GInstr} (h1 : barOK gi = true) {sy : Bool} {a : Operand B32} {b : Option (Operand B32)}
    (h2 : gi.instr = .bar sy a b) : sy = true ∧ a = .imm 0 ∧ b = none := by
  unfold barOK at h1
  rw [h2] at h1
  split at h1 <;> simp_all

end Bar

end Sol.Tc.GemmInvG
