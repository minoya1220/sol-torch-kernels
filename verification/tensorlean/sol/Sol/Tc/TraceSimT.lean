import Sol.Tc.TraceSim

/-! # A trace simulation with a tail (`TraceSimT`)

`traceSim` for a trace that stops at place `kE`, where the threads stop taking the same branches:
from `kE` on, a thread follows a `SymContT` derivation of the trace's continuation there (`htail`),
as `SymStmtT.toThreadSim` does. A GEMM with partial edge tiles reaches its per-thread store branches
there. The trace's writes are `W_pre`, the tail's `wsT`; the thread's are `W_pre ++ wsT`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section SimT

variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}
  {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {S : Nat → Option TSt} {body : Stmt} {W_all : List SymGlobalWrite} {kE : Nat}
  {rT : SymRegs} {wsT : List SymGlobalWrite}

variable (hinit : ∀ rf : RegFile 𝕜,
    (S 0).isSome ∧ (∀ s, S 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal envV M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal envV M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid }))
  (hnext : ∀ k s s' r, S k = some s → tstep iexec dec s = some (s', r) → S (k + 1) = some s')
  (hendT : ∀ k s, S k = some s → tstep iexec dec s = none → k = kE ∨ s.cont = [] ∨ s.exited = true)
  (hexc : ∀ k s, S k = some s → s.exited = true → s.cont = [])
  (hinstr : ∀ k s gi rest r, S k = some s → s.cont = .instr gi :: rest → iexec s.regs gi = some r →
    SymStmtT L tid envV M₀ R_env K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ g b, dec g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)))

include hnext hendT hexc hdec hinstr in
/-- One `sexec` step from a thread at place `k` lands at place `k + 1`. -/
theorem tinvT_step {k : Nat} (hk : k ≠ kE) {ex : SymGlobalWrite → Prop} {st st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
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
      rcases hendT k s hSk hts with h | h | h
      · exact hk h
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
      rcases hendT k s hSk h with h | h | h
      · exact hk h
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


/-- The thread's state in the tail: registers `r`, writes `ex` done. -/
def TailInv (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) (K : Nat → Option Nat) (rT : SymRegs) (W_all : List SymGlobalWrite)
    (r : SymRegs) (ex : SymGlobalWrite → Prop) (st : SThread 𝕜) : Prop :=
  ∃ ws_rem : List SymGlobalWrite,
    r.DescribesVal envV M₀ st.th.regs ∧ r.BaseReadsVal envV M₀ st.th ∧
    (st.th.status = .exited → ∀ sw ∈ ws_rem, ∀ a, ¬ sw.RunsAt envV M₀ a) ∧
    SymContT L tid envV M₀ R_env K r st.cont rT ws_rem ∧
    (∀ sw ∈ ws_rem, sw ∈ W_all) ∧
    (∀ sw ∈ W_all, ∀ a, sw.RunsAt envV M₀ a → ex sw ∨ sw ∈ ws_rem)

/-- The thread invariant of `traceSimT`: at place `k` of the trace, or in the tail. -/
def TInvT (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) (K : Nat → Option Nat)
    (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (S : Nat → Option TSt) (W_pre wsT : List SymGlobalWrite) (kE : Nat) (rT : SymRegs)
    (σ : Nat × (SymGlobalWrite → Prop) × Option SymRegs) (st : SThread 𝕜) : Prop :=
  match σ.2.2 with
  | none => TInv L tid envV M₀ iexec dec S W_pre σ.1 σ.2.1 st
  | some r => σ.1 = kE ∧ TailInv L tid envV M₀ R_env K rT (W_pre ++ wsT) r σ.2.1 st

variable {W_pre : List SymGlobalWrite}

include hinit hnext hendT hexc hinstr hdec in
/-- The thread simulation along the trace `S` up to `kE`, then along the tail's derivation. -/
def traceSimT
    (hafterT : ∀ k, kE < k → S k = none)
    (hkE : ∀ s, S kE = some s → tstep iexec dec s = none)
    (hlive : ∀ k s, S k = some s → s.cont ≠ [] ∧ s.exited = false)
    (htail : ∀ s, S kE = some s → SymContT L tid envV M₀ R_env K s.regs.toSymRegs s.cont rT wsT)
    (hW : ∀ k sw, sw ∈ writesAt iexec dec S k → sw ∈ W_pre)
    (hWc : ∀ sw ∈ W_pre, ∃ k, sw ∈ writesAt iexec dec S k) :
    ThreadSim L tid envV M₀ R_env (W_pre ++ wsT) body where
  State := Nat × (SymGlobalWrite → Prop) × Option SymRegs
  init _ := (0, fun _ => False, none)
  inv σ st := TInvT L tid envV M₀ R_env K iexec dec S W_pre wsT kE rT σ st
  execd σ sw := σ.2.1 sw
  init_inv rf := by
    obtain ⟨hsome, hall⟩ := hinit rf
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hc, hex, hr, hb⟩ := hall s hs
    refine ⟨s, hs, hc.symm, hr, hb, ⟨fun h => by simp at h, fun sw hsw a _ => ?_⟩⟩
    obtain ⟨k, hk⟩ := hWc sw hsw
    exact Or.inr ⟨k, Nat.zero_le _, hk⟩
  init_execd _ _ h := h
  step_sound := fun ⟨k, ex, md⟩ st st' sh sh' hinv hstat hreads hshl hstep => by
    cases md with
    | none =>
      change TInv L tid envV M₀ iexec dec S W_pre k ex st at hinv
      by_cases hk : k = kE
      · subst hk
        obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
        have hc := htail s hSk
        obtain ⟨th, cont⟩ := st
        simp only at hcont hr hbase hexit hcov hstat hshl hstep
        subst hcont
        have hne := (hlive k s hSk).1
        generalize hcl : s.cont = cl at hc hstep hshl hne
        cases hc with
        | nil => exact absurd rfl hne
        | @cons _ r₁ _ s0 kk ws₁ ws_k e_s hexit0 hs hk =>
          obtain ⟨r', ws_rem', ops, hr', hbase', hexit', hcont', hglob', hops_in, hrem_sub, hrem_cov⟩ :=
            sexec_step_symStmtT hs rfl (fun _ h => h) hk hexit0 hr hbase hstat hreads
              (fun gi hgi => hshl gi kk (by rw [← hgi])) hstep
          refine ⟨(k, fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops, some r'), ops,
            ⟨rfl, ws_rem', hr', hbase', hexit', hcont', fun sw hsw => ?_, fun sw hsw a hra => ?_⟩,
            hglob', fun op hop => ?_, fun _ => Iff.rfl⟩
          · exact List.mem_append_right _ (hrem_sub sw hsw)
          · rcases List.mem_append.mp hsw with hpre | htl
            · rcases hcov sw hpre a hra with h | ⟨k', hk', hin⟩
              · exact Or.inl (Or.inl h)
              · exfalso
                rcases Nat.lt_or_ge k k' with hlt | hge
                · simp [writesAt, hafterT k' hlt] at hin
                · have : k' = k := by omega
                  subst this
                  simp [writesAt, hSk, hkE s hSk] at hin
            · rcases hrem_cov sw (by simpa using htl) a hra with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · obtain ⟨hmem1, hmatch⟩ := hops_in op hop
            exact ⟨List.mem_append_right _ (List.mem_append_left _ hmem1), hmatch⟩
      · obtain ⟨ops, hinv', hglob, hops⟩ :=
          tinvT_step hnext hendT hexc hinstr hdec hk hinv hstat hreads hshl hstep
        exact ⟨(k + 1, fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops, none), ops, hinv', hglob,
          fun e he => ⟨List.mem_append_left _ (hW k _ (hops e he).1), (hops e he).2⟩, fun sw => Iff.rfl⟩
    | some r_cur =>
      obtain ⟨hkk, ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
      obtain ⟨th, cont⟩ := st
      cases hcont with
      | nil => simp [sexec] at hstep
      | @cons _ r₁ _ s0 kk ws₁ ws_k e_s hexit hs hk =>
        obtain ⟨r', ws_rem', ops, hr', hbase', hexit', hcont', hglob', hops_in, hrem_sub, hrem_cov⟩ :=
          sexec_step_symStmtT hs rfl (fun _ h => h) hk hexit hr hbase hstat hreads
            (fun gi hgi => hshl gi kk (by subst hgi; rfl)) hstep
        refine ⟨(k, fun sw => ex sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops, some r'), ops,
          ⟨hkk, ws_rem', hr', hbase', hexit', hcont', fun sw hsw => hsub sw (hrem_sub sw hsw), ?_⟩,
          hglob', ?_, fun _ => Iff.rfl⟩
        · intro sw hsw a hrun
          rcases hcov sw hsw a hrun with hex_old | hrem_old
          · exact Or.inl (Or.inl hex_old)
          · rcases hrem_cov sw hrem_old a hrun with hex_new | hrem_new
            · exact Or.inl (Or.inr hex_new)
            · exact Or.inr hrem_new
        · intro op hop
          obtain ⟨hmem1, hmatch⟩ := hops_in op hop
          exact ⟨hsub op.1 (List.mem_append_left _ hmem1), hmatch⟩
  bar_resume := fun ⟨k, ex, md⟩ st b hinv hbar => by
    cases md with
    | none =>
      obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
      exact ⟨s, hSk, hcont, hr, baseReadsVal_congr hbase rfl rfl, fun h => by
        simp [SCTAConfig.setStatus] at h, hcov⟩
    | some r =>
      obtain ⟨hkk, ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
      exact ⟨hkk, ws_rem, hr, hbase, fun h => by simp [SCTAConfig.setStatus] at h, hcont, hsub, hcov⟩
  done_complete := fun ⟨k, ex, md⟩ st hinv hdone sw hsw a hra => by
    cases md with
    | none =>
      obtain ⟨s, hSk, hcont, hr, hbase, hexit, hcov⟩ := hinv
      exfalso
      obtain ⟨hne, hnex⟩ := hlive k s hSk
      rcases hdone with h | h
      · have := hexit h; rw [hnex] at this; cases this
      · rw [h] at hcont; exact hne hcont.symm
    | some r =>
      obtain ⟨_, ws_rem, _, _, hexit, hcont, _, hcov⟩ := hinv
      rcases hcov sw hsw a hra with hex | hrem
      · exact hex
      · rcases hdone with hstat_ex | hnil
        · exact False.elim (hexit hstat_ex sw hrem a hra)
        · rw [hnil] at hcont
          cases hcont
          cases hrem

end SimT

end Sol.Tc.SymTc
