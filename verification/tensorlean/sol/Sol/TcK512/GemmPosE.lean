import Sol.TcK512.GemmTraceVE
import Sol.TcK512.GemmPosG

/-! # The GEMM's trace by place: what each step runs

Thread-independent facts about the places of the GEMM's trace, read off the kernel-checked table
(`gemm_tab`): which kind of instruction each place runs (`kdAt`), how many barriers, commits and
waits come before it, and so on. A thread's simulation state is its place, so the CTA invariant
(`Sol.TcK512.GemmInvG`) states where the threads stand by these. -/

set_option linter.unusedSectionVars false

namespace Sol.TcK512.GemmPosE
open Sol.Tc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK512.GemmRunE
open Sol.TcK512.GemmPosG (Kd kdOf subAt_instr_mem frame_instr_mem instrAt sitesUnique sitesUnique_ok find_site_of_mem instrAt_of_mem)
open Sol.Tc.Gemm (body flat)

/-- Entry `k` of the trace's table. -/
def tabAt (m k : Nat) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (tabAtV m k).getD ((0, 0), [], none, none)

/-- The kind of instruction place `k` runs (`other` for a structural step). -/
def kdAt (m k : Nat) : Kd :=
  match (tabAt m k).1.1 with
  | 0 => .other
  | s + 1 => match instrAt s with
    | some g => kdOf g.instr
    | none => .other

/-- The occurrence of place `k`'s instruction. -/
def occAt (m k : Nat) : Nat := (tabAt m k).1.2

/-- Place `k`'s continuation, by places in the body. -/
def frAt (m k : Nat) : List Frame := (tabAt m k).2.1

/-- The loop register's constant value at place `k`, where it is a constant. -/
def c668 (m k : Nat) : Option Int := (tabAt m k).2.2.1

/-- `%r664`'s constant value at place `k`, where it is a constant. -/
def c664 (m k : Nat) : Option Int := (tabAt m k).2.2.2

section
variable {m : Nat} (hm : m < 16)
include hm

theorem gemmS_lt {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hne : s.cont ≠ []) : k < endV m := by
  obtain ⟨c, hc, hd⟩ := codedS_some h
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
  · subst heq
    rw [(runV hm).1] at hc
    cases hc
    simp only [cdecode, (runV hm).2, List.mapM_nil] at hd
    change some _ = some s at hd
    cases hd
    exact hne rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = endV m + (j + 1) := ⟨k - endV m - 1, by omega⟩
    rw [cstepN_add, (runV hm).1] at hc
    have hnone : ctstep body iex (decV m) (cEndV m) = none := by simp [ctstep, (runV hm).2]
    simp only [Option.bind_some] at hc
    rw [cstepN_none hnone] at hc
    cases hc

/-- What the table says of a place before the end: the coded state it stands for. -/
theorem pos_info {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hk : k < endV m) :
    ∃ c, cdecode body c = some s ∧ tabAt m k = ginfo c := by
  obtain ⟨c, hc1, hd⟩ := codedS_some h
  obtain ⟨c', hc2, ht⟩ := gemm_tabV hm k hk
  rw [hc1] at hc2; cases hc2
  exact ⟨c, hd, by simp [tabAt, ht]⟩

end

theorem cdecode_regs {c : CSt} {s : TSt} (h : cdecode body c = some s) : s.regs = c.regs := by
  simp only [cdecode, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h; rfl

section
variable {m : Nat} (hm : m < 16)
include hm

/-- The loop registers' constants, as the table has them, are the trace state's. -/
theorem pos_consts {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hk : k < endV m) :
    c668 m k = cstOf (s.regs.get B32 668) ∧ c664 m k = cstOf (s.regs.get B32 664) := by
  obtain ⟨c, hd, ht⟩ := pos_info hm h hk
  rw [cdecode_regs hd]
  simp [c668, c664, ht, ginfo]

/-- What the table says of a place whose head is an instruction: the instruction's site and
occurrence, its kind, and that it is the body's. -/
theorem head_info {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (h : gemmSV m k = some s)
    (hc : s.cont = .instr gi :: rest) :
    k < endV m ∧ (tabAt m k).1 = (gi.site + 1, (occOf K s.regs gi.site).getD 0) ∧ gi ∈ flat body ∧
      kdAt m k = kdOf gi.instr := by
  have hk := gemmS_lt hm h (by rw [hc]; simp)
  obtain ⟨c, hd, ht⟩ := pos_info hm h hk
  simp only [cdecode, Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp only at hc
  subst hc
  obtain ⟨fr, regs, ex⟩ := c
  simp only at hl ⊢
  cases fr with
  | nil => simp at hl
  | cons f k' =>
    obtain ⟨st, l', hst, _, hll⟩ := mapM_cons_some hl
    simp only [List.cons.injEq] at hll
    obtain ⟨rfl, _⟩ := hll
    have hmem := frame_instr_mem hst
    have htab : (tabAt m k).1 = (gi.site + 1, (occOf K regs gi.site).getD 0) := by
      rw [ht]; simp [ginfo, hst]
    refine ⟨hk, htab, hmem, ?_⟩
    simp [kdAt, htab, instrAt_of_mem hmem]

/-- Place `k`'s continuation is the trace state's, by the table's places. -/
theorem pos_fr {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hk : k < endV m) :
    (frAt m k).mapM (Frame.dec body) = some s.cont := by
  obtain ⟨c, hd, ht⟩ := pos_info hm h hk
  simp only [cdecode, Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp [frAt, ht, ginfo, hl]

end

end Sol.TcK512.GemmPosE

namespace Sol.TcK512.GemmPosE
open Sol.Tc
open Sol.TcK512.GemmRunE

/-- A check of every place of every choice's trace: the shared places once (choice 0's), each
tail's places by choice. -/
def allPlaces (f : Nat → Nat → Bool) : Bool :=
  (List.range kE).all (f 0) && (List.range 16).all fun m => (List.range (lenV m)).all fun j => f m (kE + j)

/-- A check that reads a place of the shared trace the same in every choice holds at every place of
every choice's trace. -/
theorem allPlaces_at {f : Nat → Nat → Bool} (h : allPlaces f = true)
    (hpre : ∀ m k, k < kE → f m k = f 0 k) {m k : Nat} (hm : m < 16) (hk : k < endV m) : f m k = true := by
  simp only [allPlaces, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  by_cases hkE : k < kE
  · rw [hpre m k hkE]; exact h.1 k hkE
  · have := h.2 m hm (k - kE) (by simp only [endV] at hk; omega)
    rwa [show kE + (k - kE) = k by omega] at this

theorem tabAt_pre' (m : Nat) {k : Nat} (hk : k < kE) : tabAt m k = tabAt 0 k := by
  simp [tabAt, tabAtV, hk]

theorem kdAt_pre' (m : Nat) {k : Nat} (hk : k < kE) : kdAt m k = kdAt 0 k := by
  simp [kdAt, tabAt_pre' m hk]

theorem frAt_pre (m : Nat) {k : Nat} (hk : k < kE) : frAt m k = frAt 0 k := by
  simp [frAt, tabAt_pre' m hk]

end Sol.TcK512.GemmPosE
