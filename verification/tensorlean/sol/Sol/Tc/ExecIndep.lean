import Sol.Tc.SymTc

/-! # Thread steps that do not read global memory

`okI` lists the instruction forms of the GEMM (and kernels like it) whose thread step reads no
global memory: `exec_indep` says such a step's thread result is the same whatever global memory
holds, and `exec_cpGroups` says only `cp.async.commit_group` counts a copy group. With them the CTA
proof follows a thread's registers across its own steps without the grid's fact about global
memory. -/
open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.Tc.SymTc
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The instruction forms whose thread result does not depend on global memory: none reads it. -/
def okI : Instr → Bool
  | .ld .param .. | .ldv .param .. | .mov .. | .movSReg .. | .shr .. | .ibin .. | .setp .. | .pbin ..
  | .selp .. | .madLo .. | .cvt .. | .shl .. | .stv .shared .. | .stv .global .. | .mulWide ..
  | .cpAsync .. | .cpAsyncCommit | .prmt .. | .unpack .. | .cpAsyncWait _ | .pack .. | .iun .. | .fbin ..
  | .st .shared .. | .ldv .shared .. | .ret => true
  | _ => false

set_option linter.unusedSimpArgs false

theorem foldlM_write_ne_none (sp : Space) (hsp : sp = .global ∨ sp = .shared) (l : List (Nat × Val 𝕜))
    (b c : Nat) (w : Width) :
    ∀ sh : CTAShared 𝕜, l.foldlM (fun (sh : CTAShared 𝕜) (x : Nat × Val 𝕜) => sh.write sp (b + x.1 * c) w x.2) sh ≠ none := by
  induction l with
  | nil => intro sh; simp
  | cons e l ih =>
    intro sh
    rcases hsp with rfl | rfl <;> simp only [List.foldlM_cons, CTAShared.write] <;> exact ih _

set_option hygiene false in
macro "ind_tac" : tactic => `(tactic| (
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell, Launch.read, CTAShared.write] at h ⊢
  (repeat' split at h) <;> (try (cases h; done)) <;>
    (first | (injection h with h1 h2; subst h1) | skip) <;>
    (repeat' split) <;> simp_all [CTAShared.mbarIn, CTAShared.mbarAt, CTAShared.store, Launch.spaceAt]) <;>
    (try (obtain ⟨x, hx, hs⟩ := ‹∃ x, _›; simp_all)) <;> (try (obtain ⟨x, hx, hs⟩ := ‹∃ x, _›; simp_all)))

set_option maxHeartbeats 4000000 in
theorem exec_indep {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (h : exec L tid i th sh = .next th' sh') (g : Mem 𝕜) :
    ∃ sh₀, exec L tid i th { sh with global := g } = .next th' sh₀ := by
  cases i
  case ld sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> ind_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> ind_tac
  case st sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> ind_tac
  case stv sp t w a src =>
    cases sp <;> simp only [okI] at hi
    all_goals
      simp only [exec, withSome] at h ⊢
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h1
      (repeat' split) <;> (try simp_all)
      all_goals exfalso
      all_goals rename_i hn
      all_goals (try simp only [Launch.spaceAt] at hn)
      all_goals (try exact foldlM_write_ne_none .global (.inl rfl) _ _ _ _ _ hn)
      all_goals (try exact foldlM_write_ne_none .shared (.inr rfl) _ _ _ _ _ hn)
      all_goals (try (obtain ⟨x, hx, hs⟩ := hn; simp_all [CTAShared.mbarAt]))
  all_goals simp only [okI] at hi
  all_goals (try contradiction)
  all_goals ind_tac

theorem execAccess_indep {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (h : execAccess L tid i th sh = .next th' sh') (g : Mem 𝕜) :
    ∃ sh₀, execAccess L tid i th { sh with global := g } = .next th' sh₀ := by
  unfold execAccess at h ⊢
  have hinf : ({ sh with global := g } : CTAShared 𝕜).inflight = sh.inflight := rfl
  rw [hinf]
  split_ifs at h ⊢
  split at h
  · next th₁ sh₁ he =>
    cases h
    obtain ⟨sh₀, h₀⟩ := exec_indep hi he g
    rw [h₀]
    exact ⟨_, rfl⟩
  · next o hne =>
    cases o <;> simp_all

theorem execG_indep {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI gi.instr = true) (h : execG L tid gi th sh = .next th' sh') (g : Mem 𝕜) :
    ∃ sh₀, execG L tid gi th { sh with global := g } = .next th' sh₀ := by
  cases hg : gi.guard with
  | none => simp only [execG, hg] at h ⊢; exact execAccess_indep hi h g
  | some c =>
    simp only [execG, hg] at h ⊢
    split_ifs at h ⊢
    · exact execAccess_indep hi h g
    · cases h; exact ⟨_, rfl⟩

set_option hygiene false in
macro "grp_tac" : tactic => `(tactic| (
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell, Launch.read, CTAShared.write] at h ⊢
  (repeat' split at h) <;> (try (cases h; done)) <;>
    (first | (injection h with h1 h2; subst h1) | skip) <;>
    (try simp only [Thread.next, foldl_set_cpGroups]) <;>
    simp_all [Thread.next, Thread.set, Thread.setInt, Thread.setOpt, isCommitI, foldl_set_cpGroups] <;>
    (repeat' split) <;> (try simp_all)))

set_option maxHeartbeats 4000000 in
theorem foldl_set_cpGroups {w : Width} : ∀ (l : List (Reg (.bits w) × Val 𝕜)) (th : Thread 𝕜),
    (l.foldl (fun (th : Thread 𝕜) (x : Reg (.bits w) × Val 𝕜) => th.set x.1 x.2) th).cpGroups = th.cpGroups
  | [], _ => rfl
  | x :: l, th => by rw [List.foldl_cons, foldl_set_cpGroups l]; rfl

def isCommitI : Instr → Bool
  | .cpAsyncCommit => true
  | _ => false

/-- Among `okI`'s forms, only `cp.async.commit_group` changes the thread's copy-group count. -/
theorem exec_cpGroups {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (h : exec L tid i th sh = .next th' sh') :
    th'.cpGroups = th.cpGroups + (if isCommitI i then 1 else 0) := by
  cases i
  case ld sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> grp_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> grp_tac
  case st sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> grp_tac
  case stv sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> grp_tac
  all_goals simp only [okI] at hi
  all_goals (try contradiction)
  all_goals grp_tac

theorem execG_cpGroups {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI gi.instr = true) (hg : gi.guard = none) (h : execG L tid gi th sh = .next th' sh') :
    th'.cpGroups = th.cpGroups + (if isCommitI gi.instr then 1 else 0) := by
  unfold execG at h
  rw [hg] at h
  simp only at h
  unfold execAccess at h
  split_ifs at h
  split at h
  · next th₁ sh₁ he => cases h; simpa using exec_cpGroups hi he
  · next o hne => cases o <;> simp_all

set_option hygiene false in
macro "bars_tac" : tactic => `(tactic| (
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell, Launch.read] at h ⊢
  (repeat' split at h) <;> (try (cases h; done)) <;>
    (first | (injection h with h1 h2; subst h2) | skip) <;>
    (try simp only [CTAShared.write, CTAShared.store, Launch.spaceAt] at *) <;> (try subst_vars) <;>
    (try simp_all) ))

theorem foldlM_write_bars (sp : Space) (l : List (Nat × Val 𝕜)) (b c : Nat) (w : Width) :
    ∀ (sh sh' : CTAShared 𝕜), l.foldlM (fun (sh : CTAShared 𝕜) (x : Nat × Val 𝕜) => sh.write sp (b + x.1 * c) w x.2) sh = some sh' →
      sh'.bars = sh.bars ∧ sh'.mbar = sh.mbar := by
  induction l with
  | nil => intro sh sh' h; simp at h; subst h; exact ⟨rfl, rfl⟩
  | cons e l ih =>
    intro sh sh' h
    simp only [List.foldlM_cons] at h
    cases sp <;> simp only [CTAShared.write] at h <;>
      (try (cases h; done)) <;>
      (first
        | (obtain ⟨h1, h2⟩ := ih _ _ h; exact ⟨h1, h2⟩)
        | skip)

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms leave the barriers and the mbarriers as they are. -/
theorem exec_bars {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (h : exec L tid i th sh = .next th' sh') : sh'.bars = sh.bars ∧ sh'.mbar = sh.mbar := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI] at hi
    all_goals
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h2
      rename_i hf
      exact foldlM_write_bars _ _ _ _ _ _ _ hf
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI] at hi <;> (try contradiction)
    all_goals
      simp only [exec, withSome, Launch.spaceAt, CTAShared.write] at h
      (repeat' split at h) <;> (try (cases h; done))
      all_goals
        injection h with h1 h2
        rw [← h2]
        exact ⟨rfl, rfl⟩
  case ld sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> bars_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI] at hi <;> bars_tac
  all_goals simp only [okI] at hi
  all_goals (try contradiction)
  all_goals bars_tac

end Sol.Tc.SymTc
