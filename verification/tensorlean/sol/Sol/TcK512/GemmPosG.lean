import Sol.TcK512.GemmTraceG

/-! # The GEMM's trace by place: what each step runs

Thread-independent facts about the places of the GEMM's trace, read off the kernel-checked table
(`gemm_tab`): which kind of instruction each place runs (`kdAt`), how many barriers, commits and
waits come before it, and so on. A thread's simulation state is its place, so the CTA invariant
(`Sol.TcK512.GemmInvG`) states where the threads stand by these. -/

set_option linter.unusedSectionVars false

namespace Sol.TcK512.GemmPosG
open Sol.Tc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK512.GemmRunG
open Sol.Tc.Gemm (body flat)

/-- The kinds of instruction the invariant tells apart. -/
inductive Kd where
  | bar | cpa | commit | wait (n : Nat) | ldm | mma | stvsh | stsh | ldvsh | other
  deriving DecidableEq, Repr

def kdOf : Instr → Kd
  | .bar .. => .bar
  | .cpAsync .. => .cpa
  | .cpAsyncCommit => .commit
  | .cpAsyncWait n => .wait n
  | .ldmatrix .. => .ldm
  | .mmaSync .. => .mma
  | .stv .shared .. => .stvsh
  | .st .shared .. => .stsh
  | .ldv .shared .. => .ldvsh
  | _ => .other

/-- The sub-statements' instructions are the body's. -/
theorem subAt_instr_mem : ∀ (s : Stmt) (p : List Nat) (gi : GInstr), subAt s p = some (.instr gi) → gi ∈ flat s
  | .instr g, [], gi, h => by simp [subAt] at h; subst h; simp [flat]
  | .skip, [], gi, h => by simp [subAt] at h
  | .seq _ _, [], gi, h => by simp [subAt] at h
  | .ite _ _ _, [], gi, h => by simp [subAt] at h
  | .doWhile _ _, [], gi, h => by simp [subAt] at h
  | .skip, _ :: _, gi, h => by simp [subAt] at h
  | .instr _, _ :: _, gi, h => by simp [subAt] at h
  | .seq a b, 0 :: p, gi, h => by simp only [subAt] at h; simp [flat, subAt_instr_mem a p gi h]
  | .seq a b, 1 :: p, gi, h => by simp only [subAt] at h; simp [flat, subAt_instr_mem b p gi h]
  | .seq a b, (n + 2) :: p, gi, h => by simp [subAt] at h
  | .ite _ a b, 0 :: p, gi, h => by simp [subAt] at h
  | .ite _ a b, 1 :: p, gi, h => by simp only [subAt] at h; simp [flat, subAt_instr_mem a p gi h]
  | .ite _ a b, 2 :: p, gi, h => by simp only [subAt] at h; simp [flat, subAt_instr_mem b p gi h]
  | .ite _ a b, (n + 3) :: p, gi, h => by simp [subAt] at h
  | .doWhile b _, 0 :: p, gi, h => by simp only [subAt] at h; simp [flat, subAt_instr_mem b p gi h]
  | .doWhile b _, (n + 1) :: p, gi, h => by simp [subAt] at h

theorem frame_instr_mem {f : Frame} {gi : GInstr} (h : f.dec body = some (.instr gi)) : gi ∈ flat body := by
  cases f with
  | sub p => exact subAt_instr_mem body p gi h
  | test p =>
    simp only [Frame.dec] at h
    split at h <;> simp at h
  | skip => simp [Frame.dec] at h

/-- The body's instruction at a site. -/
def instrAt (s : Nat) : Option GInstr := (flat body).find? (·.site = s)

/-- Sites are unique in the body, so a site names its instruction. -/
def sitesUnique : Bool := decide ((flat body).map (·.site)).Nodup

theorem sitesUnique_ok : sitesUnique = true := by decide +kernel

theorem find_site_of_mem {l : List GInstr} (hu : (l.map (·.site)).Nodup) {gi : GInstr} (hm : gi ∈ l) :
    l.find? (·.site = gi.site) = some gi := by
  induction l with
  | nil => simp at hm
  | cons g l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : g.site ≠ gi.site := fun he => hu.1 ⟨gi, hm', he.symm⟩
      simp [List.find?_cons, hne, ih hu.2 hm']

theorem instrAt_of_mem {gi : GInstr} (hm : gi ∈ flat body) : instrAt gi.site = some gi :=
  find_site_of_mem (by simpa [sitesUnique] using sitesUnique_ok) hm

/-- Entry `k` of the trace's table. -/
def tabAt (k : Nat) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (tab (k / 200)).getD (k % 200) ((0, 0), [], none, none)

/-- The kind of instruction place `k` runs (`other` for a structural step). -/
def kdAt (k : Nat) : Kd :=
  match (tabAt k).1.1 with
  | 0 => .other
  | s + 1 => match instrAt s with
    | some g => kdOf g.instr
    | none => .other

/-- The occurrence of place `k`'s instruction. -/
def occAt (k : Nat) : Nat := (tabAt k).1.2

/-- Place `k`'s continuation, by places in the body. -/
def frAt (k : Nat) : List Frame := (tabAt k).2.1

/-- The loop register's constant value at place `k`, where it is a constant. -/
def c668 (k : Nat) : Option Int := (tabAt k).2.2.1

/-- `%r664`'s constant value at place `k`, where it is a constant. -/
def c664 (k : Nat) : Option Int := (tabAt k).2.2.2

theorem gemmS_lt {k : Nat} {s : TSt} (h : gemmS k = some s) (hne : s.cont ≠ []) : k < 5588 := by
  obtain ⟨c, hc, hd⟩ := codedS_some h
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
  · subst heq
    rw [gemm_run.1] at hc
    cases hc
    simp only [cdecode, gemm_run.2, List.mapM_nil] at hd
    change some _ = some s at hd
    cases hd
    exact hne rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = 5588 + (j + 1) := ⟨k - 5588 - 1, by omega⟩
    rw [cstepN_add, gemm_run.1] at hc
    have hnone : ctstep body iex decAllG cEnd = none := by simp [ctstep, gemm_run.2]
    simp only [Option.bind_some] at hc
    rw [cstepN_none hnone] at hc
    cases hc

/-- What the table says of a place before the end: the coded state it stands for. -/
theorem pos_info {k : Nat} {s : TSt} (h : gemmS k = some s) (hk : k < 5588) :
    ∃ c, cdecode body c = some s ∧ tabAt k = ginfo c := by
  obtain ⟨c, hc1, hd⟩ := codedS_some h
  obtain ⟨c', hc2, ht⟩ := gemm_tab k hk
  rw [hc1] at hc2; cases hc2
  exact ⟨c, hd, by simp [tabAt, List.getD_eq_getElem?_getD, ht]⟩

theorem cdecode_regs {c : CSt} {s : TSt} (h : cdecode body c = some s) : s.regs = c.regs := by
  simp only [cdecode, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h; rfl

/-- The loop registers' constants, as the table has them, are the trace state's. -/
theorem pos_consts {k : Nat} {s : TSt} (h : gemmS k = some s) (hk : k < 5588) :
    c668 k = cstOf (s.regs.get B32 668) ∧ c664 k = cstOf (s.regs.get B32 664) := by
  obtain ⟨c, hd, ht⟩ := pos_info h hk
  rw [cdecode_regs hd]
  simp [c668, c664, ht, ginfo]

/-- What the table says of a place whose head is an instruction: the instruction's site and
occurrence, its kind, and that it is the body's. -/
theorem head_info {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (h : gemmS k = some s)
    (hc : s.cont = .instr gi :: rest) :
    k < 5588 ∧ (tabAt k).1 = (gi.site + 1, (occOf K s.regs gi.site).getD 0) ∧ gi ∈ flat body ∧
      kdAt k = kdOf gi.instr := by
  have hk := gemmS_lt h (by rw [hc]; simp)
  obtain ⟨c, hd, ht⟩ := pos_info h hk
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
    have htab : (tabAt k).1 = (gi.site + 1, (occOf K regs gi.site).getD 0) := by
      rw [ht]; simp [ginfo, hst]
    refine ⟨hk, htab, hmem, ?_⟩
    simp [kdAt, htab, instrAt_of_mem hmem]

/-- Place `k`'s continuation is the trace state's, by the table's places. -/
theorem pos_fr {k : Nat} {s : TSt} (h : gemmS k = some s) (hk : k < 5588) :
    (frAt k).mapM (Frame.dec body) = some s.cont := by
  obtain ⟨c, hd, ht⟩ := pos_info h hk
  simp only [cdecode, Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp [frAt, ht, ginfo, hl]

end Sol.TcK512.GemmPosG
