import Sol.Tc.PathExecT

/-! # A thread simulation along a fixed trace (`TraceSim`)

For one fixed launch whose threads all take the same branches, a thread's run is one sequence of
states: the continuation `sexec` holds, and the certifier's registers there. `tstep` is one step of
that sequence: `sexec`'s structural steps (with the branch decision `dec` takes from the guard's
term), or one instruction through an executor `iexec` (in practice `pathExecT` on `.instr gi`).

`TraceSim.sim` is a `GridSoundVal.ThreadSim` whose state is the index `k` of the thread's place in
the sequence `S`, with the writes done so far. Unlike `SymStmtT.toThreadSim`, the place is
explicit, so a CTA invariant can say where each thread stands (in the pipeline, relative to the
barriers and `cp.async` waits) by the indices alone. The kernel supplies `S` with `S 0` the start,
each `S (k + 1)` the `tstep` of `S k` (`hnext`), the run ending only where the continuation is
empty or the thread has exited (`hend`), and a `SymStmtT` derivation for each instruction step
(`hinstr`), from `pathExecT_sound`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A state of the trace: the continuation, the certifier's registers, and whether the thread has
exited (by an unguarded `ret`). -/
structure TSt where
  cont : List Stmt
  regs : PureRegs
  exited : Bool := false

def nilRes (pr : PureRegs) : PureExecResult := ⟨pr, [], [], [], [], false⟩

def isRetI : Instr → Bool
  | .ret => true
  | _ => false

/-- The instruction step of the trace, once it is known not to be a branch. -/
def tinstr (iexec : PureRegs → GInstr → Option PureExecResult) (s : TSt) (gi : GInstr) (k : List Stmt) :
    Option (TSt × PureExecResult) :=
  match iexec s.regs gi with
  | none => none
  | some r =>
    if r.mayExit then
      (if isRetI gi.instr && gi.guard.isNone && k.isEmpty then some (⟨k, r.regs, true⟩, r) else none)
    else some (⟨k, r.regs, false⟩, r)

/-- One step of the trace. -/
def tstep (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (s : TSt) : Option (TSt × PureExecResult) :=
  if s.exited then none else
  match s.cont with
  | [] => none
  | .skip :: k => some ({ s with cont := k }, nilRes s.regs)
  | .seq a b :: k => some ({ s with cont := a :: b :: k }, nilRes s.regs)
  | .ite c a b :: k =>
    match dec (s.regs.guard c) with
    | some true => some ({ s with cont := a :: k }, nilRes s.regs)
    | some false => some ({ s with cont := b :: k }, nilRes s.regs)
    | none => none
  | .doWhile b c :: k => some ({ s with cont := b :: .ite c (.doWhile b c) .skip :: k }, nilRes s.regs)
  | .instr gi :: k =>
    match gi.instr with
    | .bra _ => none
    | _ => tinstr iexec s gi k

/-- The writes a trace step records, if `S k` steps. -/
def writesAt (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (S : Nat → Option TSt) (k : Nat) : List SymGlobalWrite :=
  match S k with
  | some s => match tstep iexec dec s with
    | some (_, r) => r.writes
    | none => []
  | none => []

theorem tstep_instr {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    {s : TSt} {gi : GInstr} {k : List Stmt} (hnex : s.exited = false) (hc : s.cont = .instr gi :: k)
    (hnb : ∀ tgt, gi.instr ≠ .bra tgt) : tstep iexec dec s = tinstr iexec s gi k := by
  unfold tstep
  rw [hnex, hc]
  simp only [Bool.false_eq_true, ↓reduceIte]

section Sim

variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}
  {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {S : Nat → Option TSt} {body : Stmt} {W_all : List SymGlobalWrite}

/-- The thread invariant at place `k` with writes `ex` done. -/
def TInv (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (S : Nat → Option TSt) (W_all : List SymGlobalWrite)
    (k : Nat) (ex : SymGlobalWrite → Prop) (st : SThread 𝕜) : Prop :=
  ∃ s, S k = some s ∧ st.cont = s.cont ∧
    s.regs.toSymRegs.DescribesVal envV M₀ st.th.regs ∧
    s.regs.toSymRegs.BaseReadsVal envV M₀ st.th ∧
    (st.th.status = .exited → s.exited = true) ∧
    (∀ sw ∈ W_all, ∀ a, sw.RunsAt envV M₀ a → ex sw ∨ ∃ k', k ≤ k' ∧ sw ∈ writesAt iexec dec S k')

theorem sexec_instr_cons {L : Launch 𝕜} {tid : Nat} {th : Thread 𝕜} {gi : GInstr} {k : List Stmt}
    {st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : sexec L tid ⟨th, .instr gi :: k⟩ sh = some (.next st' sh')) :
    st'.cont = k ∧ execG L tid gi th sh = .next st'.th sh' ∧ (∀ tgt, gi.instr ≠ .bra tgt) := by
  unfold sexec at h
  simp only at h
  split at h
  · cases h
  · rename_i hnb
    split at h
    · rename_i th1 sh1 he
      simp only [Option.some.injEq, SOutcome.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, he, fun tgt h' => hnb tgt h'⟩
    · cases h
    · cases h

theorem sexec_single_of_execG {L : Launch 𝕜} {tid : Nat} {th th' : Thread 𝕜} {gi : GInstr}
    {sh sh' : CTAShared 𝕜} (hnb : ∀ tgt, gi.instr ≠ .bra tgt)
    (he : execG L tid gi th sh = .next th' sh') :
    sexec L tid ⟨th, [.instr gi]⟩ sh = some (.next ⟨th', []⟩ sh') := by
  unfold sexec
  simp only [he]

variable (hinit : ∀ rf : RegFile 𝕜,
    (S 0).isSome ∧ (∀ s, S 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal envV M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal envV M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid }))
  (hnext : ∀ k s s' r, S k = some s → tstep iexec dec s = some (s', r) → S (k + 1) = some s')
  (hend : ∀ k s, S k = some s → tstep iexec dec s = none → s.cont = [] ∨ s.exited = true)
  (hafter : ∀ k s, S k = some s → tstep iexec dec s = none → ∀ k', k < k' → S k' = none)
  (hexc : ∀ k s, S k = some s → s.exited = true → s.cont = [])
  (hinstr : ∀ k s gi rest r, S k = some s → s.cont = .instr gi :: rest → iexec s.regs gi = some r →
    SymStmtT L tid envV M₀ R_env K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ g b, dec g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ k sw, sw ∈ writesAt iexec dec S k → sw ∈ W_all)
  (hWc : ∀ sw ∈ W_all, ∃ k, sw ∈ writesAt iexec dec S k)

include hnext hend hexc hdec hinstr in
/-- One `sexec` step from a thread at place `k` lands at place `k + 1`. -/
theorem tinv_step {k : Nat} {ex : SymGlobalWrite → Prop} {st st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hinv : TInv L tid envV M₀ iexec dec S W_all k ex st)
    (hstat : st.th.status = .running)
    (hreads : ∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r)
    (hshl : ∀ gi k, st.cont = .instr gi :: k → ShLoadAt L tid envV gi st.th sh)
    (hstep : sexec L tid st sh = some (.next st' sh')) :
    ∃ (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)),
      TInv L tid envV M₀ iexec dec S W_all (k + 1) (fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops) st' ∧
      sh'.global = ops.foldl (fun g (_, a, w, v) => g.store a w v) sh.global ∧
      (∀ e ∈ ops, e.1 ∈ writesAt iexec dec S k ∧ WriteMatches envV M₀ e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
  obtain ⟨th, cont⟩ := st
  simp only at hcont hr hbase hexit hcov hstat hshl hstep
  subst hcont
  have hnex : s.exited = false := by
    cases h : s.exited
    · rfl
    · exfalso
      have hc0 := hexc k s hSk h
      rw [hc0] at hstep
      simp [sexec] at hstep
  -- the structural steps
  have hstruct : ∀ (s' : TSt), tstep iexec dec s = some (s', nilRes s.regs) → s'.regs = s.regs →
      s'.exited = s.exited → st'.th = th → st'.cont = s'.cont → sh' = sh →
      ∃ (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)),
        TInv L tid envV M₀ iexec dec S W_all (k + 1) (fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops) st' ∧
        sh'.global = ops.foldl (fun g (_, a, w, v) => g.store a w v) sh.global ∧
        (∀ e ∈ ops, e.1 ∈ writesAt iexec dec S k ∧ WriteMatches envV M₀ e.1 e.2.1 e.2.2.1 e.2.2.2) := by
    intro s' hts hreg hex hth hc hsh
    refine ⟨[], ⟨s', hnext k s s' _ hSk hts, hc, ?_, ?_, ?_, ?_⟩, by rw [hsh]; rfl, by simp⟩
    · rw [hth, hreg]; exact hr
    · rw [hth, hreg]; exact hbase
    · rw [hth, hex]; exact hexit
    · intro sw hsw a hra
      rcases hcov sw hsw a hra with h | ⟨k', hk', hin⟩
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_ge k k' with hlt | hge
        · exact Or.inr ⟨k', hlt, hin⟩
        · have : k' = k := by omega
          subst this
          simp only [writesAt, hSk, hts, nilRes] at hin
          cases hin
  match hc : s.cont with
  | [] => rw [hc] at hstep; simp [sexec] at hstep
  | .skip :: rest =>
    rw [hc] at hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact hstruct { s with cont := rest } (by simp [tstep, hnex, hc]) rfl rfl rfl rfl rfl
  | .seq a b :: rest =>
    rw [hc] at hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact hstruct { s with cont := a :: b :: rest } (by simp [tstep, hnex, hc]) rfl rfl rfl rfl rfl
  | .doWhile b c :: rest =>
    rw [hc] at hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact hstruct { s with cont := b :: .ite c (.doWhile b c) .skip :: rest } (by simp [tstep, hnex, hc])
      rfl rfl rfl rfl rfl
  | .ite c a b :: rest =>
    rw [hc] at hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    cases hd : dec (s.regs.guard c) with
    | none =>
      -- a trace step exists at every running place but the last; here `tstep` would be `none`
      exfalso
      have hts : tstep iexec dec s = none := by simp [tstep, hnex, hc, hd]
      rcases hend k s hSk hts with h | h
      · rw [hc] at h; cases h
      · rw [hnex] at h; cases h
    | some bv =>
      have hev := hdec _ _ hd
      have hrv := readsVal_guard hr c
      rw [PureRegs.toSymRegs_guard] at hrv
      have hb : bv = c.holds th.regs := guard_bool_eq_of_readsVal hrv hev
      cases bv with
      | true =>
        have hh : c.holds th.regs = true := hb.symm
        refine hstruct { s with cont := a :: rest } (by simp [tstep, hnex, hc, hd]) rfl rfl rfl ?_ rfl
        simp [hh]
      | false =>
        have hh : c.holds th.regs = false := hb.symm
        refine hstruct { s with cont := b :: rest } (by simp [tstep, hnex, hc, hd]) rfl rfl rfl ?_ rfl
        simp [hh]
  | .instr gi :: rest =>
    rw [hc] at hstep hshl
    obtain ⟨hcont', hge, hnb⟩ := sexec_instr_cons hstep
    have hstep1 := sexec_single_of_execG hnb hge
    have hnone : ∀ (h : tstep iexec dec s = none), False := fun h => by
      rcases hend k s hSk h with h | h
      · rw [hc] at h; cases h
      · rw [hnex] at h; cases h
    cases hie : iexec s.regs gi with
    | none =>
      exact (hnone (by rw [tstep_instr hnex hc hnb]; simp [tinstr, hie])).elim
    | some r =>
      have hs := hinstr k s gi rest r hSk hc hie
      -- the trace's next state
      obtain ⟨s', hts, hs'c, hs'r, hs'e⟩ : ∃ s', tstep iexec dec s = some (s', r) ∧ s'.cont = rest ∧
          s'.regs = r.regs ∧ (s'.exited = false → r.mayExit = false) := by
        cases hm : r.mayExit with
        | false =>
          refine ⟨⟨rest, r.regs, false⟩, ?_, rfl, rfl, fun _ => rfl⟩
          rw [tstep_instr hnex hc hnb]; simp [tinstr, hie, hm]
        | true =>
          by_cases hcond : (isRetI gi.instr && gi.guard.isNone && rest.isEmpty) = true
          · refine ⟨⟨rest, r.regs, true⟩, ?_, rfl, rfl, fun h => by cases h⟩
            rw [tstep_instr hnex hc hnb]; simp only [tinstr, hie, hm, hcond, ↓reduceIte]
          · exfalso
            apply hnone
            rw [tstep_instr hnex hc hnb]
            simp only [tinstr, hie, hm, ↓reduceIte]
            simp only [Bool.not_eq_true] at hcond
            simp [hcond]
      have hW : writesAt iexec dec S k = r.writes := by simp [writesAt, hSk, hts]
      obtain ⟨r', ws_rem', ops, hr', hbase', _, hcont'', hglob, hops, hrem, hcov'⟩ :=
        sexec_step_symStmtT hs (r₁' := r.regs.toSymRegs) (r_end := r.regs.toSymRegs) (k := [])
          (ws_k := []) rfl (fun _ h => h) (SymContT.nil _) (by simp) hr hbase hstat hreads
          (fun gi' h => by cases h; exact hshl gi rest rfl) hstep1
      cases hcont''
      refine ⟨ops, ⟨s', hnext k s s' r hSk hts, by rw [hcont', hs'c], by rw [hs'r]; exact hr',
        by rw [hs'r]; exact hbase', ?_, ?_⟩, hglob, fun e he => by rw [hW]; exact ⟨(hops e he).1, (hops e he).2⟩⟩
      · intro hx
        cases hsx : s'.exited
        · exfalso
          have hm := hs'e hsx
          rw [hm] at hs
          exact instr_status_ne_exited hs hr hbase hstat hreads hge hx
        · rfl
      · intro sw hsw a hra
        rcases hcov sw hsw a hra with h | ⟨k', hk', hin⟩
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_ge k k' with hlt | hge'
          · exact Or.inr ⟨k', hlt, hin⟩
          · have : k' = k := by omega
            subst this
            rw [hW] at hin
            rcases hcov' sw (by simpa using hin) a hra with ⟨a', w', v', hop⟩ | h
            · exact Or.inl (Or.inr ⟨a', w', v', hop⟩)
            · simp at h

include hend hexc hinstr in
/-- A thread at place `k` whose next statement is an instruction (not a branch): the trace's
derivation for it. -/
theorem tinv_instr {k : Nat} {ex : SymGlobalWrite → Prop} {st : SThread 𝕜} {g : GInstr} {kᵢ : List Stmt}
    (hinv : TInv L tid envV M₀ iexec dec S W_all k ex st) (hc : st.cont = .instr g :: kᵢ)
    (hnb : ∀ tgt, g.instr ≠ .bra tgt) :
    ∃ s r, S k = some s ∧ iexec s.regs g = some r ∧
      SymStmtT L tid envV M₀ R_env K s.regs.toSymRegs (.instr g) r.regs.toSymRegs r.writes r.mayExit ∧
      s.regs.toSymRegs.DescribesVal envV M₀ st.th.regs ∧ s.regs.toSymRegs.BaseReadsVal envV M₀ st.th ∧
      tstep iexec dec s = tinstr iexec s g kᵢ := by
  obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
  rw [hc] at hcont
  have hnex : s.exited = false := by
    cases h : s.exited
    · rfl
    · have := hexc k s hSk h; rw [this] at hcont; cases hcont
  have hts := tstep_instr (iexec := iexec) (dec := dec) hnex hcont.symm hnb
  cases hie : iexec s.regs g with
  | none =>
    exfalso
    have hn : tstep iexec dec s = none := by rw [hts]; simp [tinstr, hie]
    rcases hend k s hSk hn with h | h
    · rw [h] at hcont; cases hcont
    · rw [hnex] at h; cases h
  | some r => exact ⟨s, r, hSk, hie, hinstr k s g kᵢ r hSk hcont.symm hie, hr, hbase, hts⟩

include hnext hend hexc hinstr in
/-- A thread at place `k` at a collective instruction, after the warp step: at place `k + 1`, given
that the step's result registers describe its new registers. -/
theorem tinv_after_coll {k : Nat} {ex : SymGlobalWrite → Prop} {st : SThread 𝕜} {g : GInstr}
    {kᵢ : List Stmt} (hinv : TInv L tid envV M₀ iexec dec S W_all k ex st) (hc : st.cont = .instr g :: kᵢ)
    (hnb : ∀ tgt, g.instr ≠ .bra tgt) {th' : Thread 𝕜}
    (hpost : ∀ (s : TSt) (r : PureExecResult), S k = some s →
      SymStmtT L tid envV M₀ R_env K s.regs.toSymRegs (.instr g) r.regs.toSymRegs r.writes r.mayExit →
      s.regs.toSymRegs.DescribesVal envV M₀ st.th.regs →
      r.writes = [] ∧ r.mayExit = false ∧ r.regs.toSymRegs.base = s.regs.toSymRegs.base ∧
        r.regs.toSymRegs.DescribesVal envV M₀ th'.regs)
    (hsb : th'.sharedBase = st.th.sharedBase) (hstat : th'.status ≠ .exited) :
    TInv L tid envV M₀ iexec dec S W_all (k + 1) ex { th := th', cont := kᵢ } := by
  obtain ⟨s, r, hSk, hie, hs, hr, hbase, hts⟩ := tinv_instr hend hexc hinstr hinv hc hnb
  obtain ⟨hw, hm, hb, hr'⟩ := hpost s r hSk hs hr
  obtain ⟨s0, hS0, _, _, _, _, hcov⟩ := hinv
  rw [hSk] at hS0; cases hS0
  have hts' : tstep iexec dec s = some (⟨kᵢ, r.regs, false⟩, r) := by
    rw [hts]; simp [tinstr, hie, hm]
  have hW : writesAt iexec dec S k = [] := by simp [writesAt, hSk, hts', hw]
  refine ⟨_, hnext k s _ r hSk hts', rfl, hr', baseReadsVal_congr hbase hb hsb,
    fun h => absurd h hstat, fun sw hsw a hra => ?_⟩
  rcases hcov sw hsw a hra with h | ⟨k', hk', hin⟩
  · exact Or.inl h
  · rcases Nat.lt_or_ge k k' with hlt | hge
    · exact Or.inr ⟨k', hlt, hin⟩
    · have : k' = k := by omega
      subst this; rw [hW] at hin; cases hin

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- The thread simulation along the trace `S`. -/
def traceSim : ThreadSim L tid envV M₀ R_env W_all body where
  State := Nat × (SymGlobalWrite → Prop)
  init _ := (0, fun _ => False)
  inv σ st := TInv L tid envV M₀ iexec dec S W_all σ.1 σ.2 st
  execd σ sw := σ.2 sw
  init_inv rf := by
    obtain ⟨hsome, hall⟩ := hinit rf
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hc, hex, hr, hb⟩ := hall s hs
    refine ⟨s, hs, hc.symm, hr, hb, ⟨fun h => by simp at h, fun sw hsw a _ => ?_⟩⟩
    obtain ⟨k, hk⟩ := hWc sw hsw
    exact Or.inr ⟨k, Nat.zero_le _, hk⟩
  init_execd _ _ h := h
  step_sound := fun ⟨k, ex⟩ st st' sh sh' hinv hstat hreads hshl hstep => by
    obtain ⟨ops, hinv', hglob, hops⟩ := tinv_step hnext hend hexc hinstr hdec hinv hstat hreads hshl hstep
    exact ⟨(k + 1, fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops), ops, hinv', hglob,
      fun e he => ⟨hW k _ (hops e he).1, (hops e he).2⟩, fun sw => Iff.rfl⟩
  bar_resume := fun ⟨k, ex⟩ st b hinv hbar => by
    obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
    refine ⟨s, hSk, hcont, hr, baseReadsVal_congr hbase rfl rfl, fun h => by
      simp [SCTAConfig.setStatus] at h, hcov⟩
  done_complete := fun ⟨k, ex⟩ st hinv hdone sw hsw a hra => by
    obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
    have hnone : tstep iexec dec s = none := by
      rcases hdone with h | h
      · simp [tstep, hexit h]
      · rw [h] at hcont
        unfold tstep
        rw [← hcont]
        split <;> rfl
    rcases hcov sw hsw a hra with h | ⟨k', hk', hin⟩
    · exact h
    · exfalso
      rcases Nat.lt_or_ge k k' with hlt | hge
      · simp [writesAt, hafter k s hSk hnone k' hlt] at hin
      · have : k' = k := by omega
        subst this
        simp [writesAt, hSk, hnone] at hin

end Sim

end Sol.Tc.SymTc
