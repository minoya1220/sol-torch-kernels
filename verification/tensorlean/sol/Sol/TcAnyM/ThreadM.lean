import Sol.TcAnyM.TraceT
import Sol.Tc.ExecIndep

/-! # Thread-step facts that hold for any K

The GEMM body is the same program for every K, so these facts about its instructions, copied from
the K = 512 proof (`Sol/TcK512/GemmThreadG.lean`, which cannot be imported beside this tree because of
a name clash), hold as they stand. -/

set_option linter.unusedSectionVars false

namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM
open Sol.Tc.Gemm (body flat)

section T
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem tinv_mono {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    {S : Nat → Option TSt} {W_all : List SymGlobalWrite} {k : Nat} {ex ex' : SymGlobalWrite → Prop}
    {st : SThread 𝕜} (h : TInv L tid envV M₀ iexec dec S W_all k ex st) (hm : ∀ sw, ex sw → ex' sw) :
    TInv L tid envV M₀ iexec dec S W_all k ex' st := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s, h1, h2, h3, h4, h5, fun sw hsw a hr => (h6 sw hsw a hr).imp (hm sw) id⟩

/-! ## The GEMM's instructions: unguarded, plain or one of four collectives -/

def coll4 : Instr → Bool
  | .ldmatrix .. | .mmaSync .. | .bar .. | .shfl .. => true
  | _ => false

def instrsOK : Bool := (flat body).all fun gi => gi.guard.isNone && (okI gi.instr || coll4 gi.instr)

theorem instrsOK_ok : instrsOK = true := by decide +kernel

theorem exec_coll4 {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hc : coll4 i = true) : exec L tid i th sh ≠ .next th' sh' := by
  cases i <;> simp only [coll4] at hc <;> (try contradiction) <;> simp only [exec, ne_eq]
  all_goals (try (intro h; cases h))
  simp only [withInt]
  split <;> (try split) <;> simp

/-- A GEMM instruction that steps a thread is unguarded and plain. -/
theorem execG_ok {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hm : gi ∈ flat body) (h : execG L tid gi th sh = .next th' sh') :
    gi.guard = none ∧ okI gi.instr = true ∧ ∃ th₁, exec L tid gi.instr th sh = .next th₁ sh' ∧
      th' = { th₁ with wg := th₁.wg.note gi.instr } := by
  have hok := List.all_eq_true.mp instrsOK_ok gi hm
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true] at hok
  obtain ⟨hg, hk⟩ := hok
  simp only [execG, hg, execAccess] at h
  split_ifs at h
  split at h
  · next th₁ sh₁ he =>
    cases h
    rcases hk with hk | hk
    · exact ⟨hg, hk, th₁, he, rfl⟩
    · exact absurd he (exec_coll4 hk)
  · next o hne => cases o <;> simp_all

/-! ## What a plain instruction changes -/

theorem foldlM_write_loc (sp : Space) (l : List (Nat × Val 𝕜)) (b c : Nat) (w : Width) :
    ∀ (sh sh' : CTAShared 𝕜), l.foldlM (fun (sh : CTAShared 𝕜) (x : Nat × Val 𝕜) => sh.write sp (b + x.1 * c) w x.2) sh = some sh' →
      sh'.inflight = sh.inflight ∧ (sp ≠ .shared → sh'.shared = sh.shared) := by
  induction l with
  | nil => intro sh sh' h; simp at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | cons e l ih =>
    intro sh sh' h
    simp only [List.foldlM_cons] at h
    cases sp <;> simp only [CTAShared.write] at h <;>
      (try (cases h; done)) <;>
      (first
        | (obtain ⟨h1, h2⟩ := ih _ _ h; exact ⟨h1, fun hs => h2 hs⟩)
        | (obtain ⟨h1, h2⟩ := ih _ _ h; exact ⟨h1, fun hs => absurd rfl hs⟩)
        | skip)

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than `cp.async` and `commit_group` leave the copies in flight as they are. -/
theorem exec_inflight {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hc : kdOf i ≠ .cpa) (hm : kdOf i ≠ .commit) (h : exec L tid i th sh = .next th' sh') :
    sh'.inflight = sh.inflight := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi
    all_goals
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h2
      rename_i hf
      exact (foldlM_write_loc _ _ _ _ _ _ _ hf).1
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction)
    all_goals
      simp only [exec, withSome, Launch.spaceAt, CTAShared.write] at h
      (repeat' split at h) <;> (try (cases h; done))
      all_goals
        injection h with h1 h2
        rw [← h2]
        all_goals rfl
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case cpAsync => simp [kdOf] at hc
  case cpAsyncCommit => simp [kdOf] at hm
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals bars_tac

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than the shared stores leave shared memory as it is. -/
theorem exec_shared {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hv : kdOf i ≠ .stvsh) (hs : kdOf i ≠ .stsh) (h : exec L tid i th sh = .next th' sh') :
    sh'.shared = sh.shared := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try simp [kdOf] at hv)
    simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    injection h with h1 h2; subst h2
    rename_i hf
    exact (foldlM_write_loc _ _ _ _ _ _ _ hf).2 (by simp [Launch.spaceAt])
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction) <;> (try simp [kdOf] at hs)
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals bars_tac

theorem foldl_set_status {w : Width} : ∀ (l : List (Reg (.bits w) × Val 𝕜)) (th : Thread 𝕜),
    (l.foldl (fun (th : Thread 𝕜) (x : Reg (.bits w) × Val 𝕜) => th.set x.1 x.2) th).status = th.status
  | [], _ => rfl
  | x :: l, th => by rw [List.foldl_cons, foldl_set_status l]; rfl

theorem setOpt_status {τ : Ty} (t : Thread 𝕜) (o : Option (Reg τ)) (v : τ.Holds 𝕜) :
    (t.setOpt o v).status = t.status := by cases o <;> rfl

set_option hygiene false in
macro "st_tac" : tactic => `(tactic| (bars_tac <;> (try simp_all [Thread.next, foldl_set_status]) <;> (try simp_all [Thread.setInt, Thread.set]) <;> (try simp only [setOpt_status])))

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than `ret` leave the thread's status as it is. -/
theorem exec_status {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hr : isRetI i = false) (h : exec L tid i th sh = .next th' sh') :
    th'.status = th.status := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi
    all_goals
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h1; rfl
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction)
    all_goals
      simp only [exec, withSome, Launch.spaceAt, CTAShared.write] at h
      (repeat' split at h) <;> (try (cases h; done))
      all_goals
        injection h with h1 h2
        rw [← h1]; rfl
  case ret => simp [isRetI] at hr
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> st_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> st_tac
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals st_tac

end T

theorem okI_kd {i : Instr} (h : okI i = true) : kdOf i ≠ .bar ∧ kdOf i ≠ .ldm ∧ kdOf i ≠ .mma := by
  cases i <;> simp only [okI, kdOf] at * <;> (try split) <;> simp_all

theorem commit_kd {i : Instr} : isCommitI i = true ↔ kdOf i = .commit := by
  cases i <;> simp only [isCommitI, kdOf] <;> (try split) <;> simp_all

theorem kd_commit {i : Instr} (h : kdOf i = .commit) : i = .cpAsyncCommit := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

theorem kd_wait {i : Instr} {m : Nat} (h : kdOf i = .wait m) : i = .cpAsyncWait m := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

theorem ret_of_isRet {i : Instr} (h : isRetI i = true) : i = .ret := by
  cases i <;> simp_all [isRetI]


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


/-- A live place: the run steps on from it, so its state has not exited. -/
theorem runT_live {M T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hk : k < endT T) {c : CSt} (hc : runT M T T0 m k = some c) :
    c.exited = false := by
  obtain ⟨e, he, -⟩ := runT_end (M := M) hM hT0 hm hT h4
  unfold runT at he hc
  rw [show endT T = k + ((endT T - k - 1) + 1) by omega, Sol.Tc.SymTc.cstepN_add, hc] at he
  simp only [Option.bind_some, cstepN] at he
  cases hx : c.exited
  · rfl
  · simp [ctstep, hx] at he

/-- The head instruction of a place with something left to run: before the end, in the body, and
of the kind the formula says. -/
theorem head_info_T {M T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) :
    k < endT T ∧ gi ∈ flat body ∧ ∀ kd, kdF T k = some kd ↔ notable (kdOf gi.instr) = true ∧ kd = kdOf gi.instr := by
  have hk := gemmST_lt' hM hT0 hm hT h4 hs (by rw [hc]; simp)
  have hs' := hs
  rw [gemmST_eq] at hs'
  cases hr : runT M T T0 m k with
  | none => rw [hr] at hs'; simp at hs'
  | some c =>
    rw [hr] at hs'
    have hx := runT_live hM hT0 hm hT h4 hk hr
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at hs'
    obtain ⟨l, hl, rfl⟩ := hs'
    simp only at hc
    subst hc
    obtain ⟨-, h2⟩ := head_kdF (M := M) hM hT0 hm hT h4 hs (by simpa using hx) rfl
    refine ⟨hk, ?_, h2⟩
    obtain ⟨fr, regs, ex⟩ := c
    simp only at hl
    cases fr with
    | nil => simp at hl
    | cons f fs =>
      obtain ⟨st', l', hst', _, hll⟩ := mapM_cons_some hl
      simp only [List.cons.injEq] at hll
      obtain ⟨rfl, _⟩ := hll
      exact frame_instr_mem hst'

section C
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## The copy-group instructions -/

/-- `commit_group`'s effect on a copy in flight. -/
def commitF (tid g : Nat) (op : AsyncOp) : AsyncOp :=
  match op with
  | .asyncCopy s d n k t none => .asyncCopy s d n k t (if t = tid then some g else none)
  | op => op

theorem exec_commit {L : Launch 𝕜} {tid : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid .cpAsyncCommit th sh = .next th' sh') :
    sh'.inflight = sh.inflight.map (commitF tid th.cpGroups) := by
  simp only [exec, Outcome.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rfl

theorem exec_wait {L : Launch 𝕜} {tid m : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.cpAsyncWait m) th sh = .next th' sh') :
    ∀ op ∈ sh.inflight, ∀ s d n k g, op = .asyncCopy s d n k tid (some g) → ¬ g + m < th.cpGroups := by
  simp only [exec] at h
  split_ifs at h with hany
  intro op hop s d n k g hop' hlt
  apply hany
  rw [List.any_eq_true]
  exact ⟨op, hop, by subst hop'; simpa using hlt⟩

end C

section S
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A GEMM thread step: a structural one, which changes nothing but the continuation, or one plain
instruction. Either way the step is the same under any global memory. -/
theorem step_kinds_T {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {L : Launch 𝕜} {tid : Nat} {st st' : SThread 𝕜} {sh sh' : CTAShared 𝕜} {k : Nat} {s : TSt}
    (hs : gemmST M T T0 m k = some s) (hc : st.cont = s.cont) (h : sexec L tid st sh = some (.next st' sh')) :
    k < endT T ∧
    ((kdF T k = none ∧ st'.th = st.th ∧ sh' = sh ∧
        ∀ g : Mem 𝕜, sexec L tid st { sh with global := g } = some (.next st' { sh with global := g })) ∨
     (∃ gi rest th₁, st.cont = .instr gi :: rest ∧ st'.cont = rest ∧
        (∀ kd, kdF T k = some kd ↔ notable (kdOf gi.instr) = true ∧ kd = kdOf gi.instr) ∧
        okI gi.instr = true ∧ exec L tid gi.instr st.th sh = .next th₁ sh' ∧
        st'.th = { th₁ with wg := th₁.wg.note gi.instr } ∧
        ∀ g : Mem 𝕜, ∃ sh₀, sexec L tid st { sh with global := g } = some (.next st' sh₀))) := by
  obtain ⟨th, cont⟩ := st
  simp only at hc
  rcases cont with _ | ⟨hd, rest⟩
  · simp [sexec] at h
  · cases hd with
    | instr gi =>
      obtain ⟨hk, hmem, hkd⟩ := head_info_T hM hT0 hm hT h4 hs hc.symm
      obtain ⟨hcont, he, hnb⟩ := sexec_instr_cons h
      obtain ⟨hg, hok, th₁, hex, hth⟩ := execG_ok hmem he
      refine ⟨hk, .inr ⟨gi, rest, th₁, rfl, hcont, hkd, hok, hex, hth, fun g => ?_⟩⟩
      obtain ⟨sh₀, h₀⟩ := execG_indep hok he g
      refine ⟨sh₀, ?_⟩
      obtain ⟨th', cont'⟩ := st'
      simp only at hcont
      subst hcont
      unfold sexec
      simp only
      rw [h₀]
    | skip | seq _ _ | ite _ _ _ | doWhile _ _ =>
      obtain ⟨hk, hkd⟩ := struct_kdF (M := M) hM hT0 hm hT h4 hs hc.symm (fun gi h => by cases h)
      refine ⟨hk, .inl ⟨hkd, ?_⟩⟩
      simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun g => by simp [sexec]⟩


end S

end Sol.TcAnyM.ThreadM
