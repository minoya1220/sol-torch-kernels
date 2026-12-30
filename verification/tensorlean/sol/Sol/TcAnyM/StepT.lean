import Sol.TcAnyM.ThreadM
import Sol.Tc.TraceSim

/-! # One thread step of the T-tile run

The K = 512 proof's `step_effects`, over the T-tile trace: a thread at place `k` lands at place
`k + 1`, and the CTA-local state changes only as the place's kind (`kdT T k`, from the event formula)
says. The instruction, branch-decision and copy obligations stay hypotheses, as at K = 512. -/

set_option linter.unusedSectionVars false

namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open Sol.Tc.Gemm (body flat)

/-- The T-tile run's executor. -/
def iexT (M T0 m : Nat) : PureRegs → GInstr → Option PureExecResult := iexC (TLy M (stwExt m (stwOf T0)))

/-- The place's kind: the formula's notable kind, `other` elsewhere. -/
def kdT (T k : Nat) : Kd := (kdF T k).getD .other

section Tr
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

theorem gemmST_next : ∀ k s s' r, gemmST M T T0 m k = some s → tstep (iexT M T0 m) (decS T) s = some (s', r) →
    gemmST M T T0 m (k + 1) = some s' := codedS_next

include hM hT0 hm hT h4 in
theorem gemmST_end : ∀ k s, gemmST M T T0 m k = some s → tstep (iexT M T0 m) (decS T) s = none →
    s.cont = [] ∨ s.exited = true := by
  obtain ⟨e, he, -, hfr⟩ := runT_end' (M := M) hM hT0 hm hT h4
  exact codedS_end he hfr

include hM hT0 hm hT h4 in
theorem gemmST_exc : ∀ k s, gemmST M T T0 m k = some s → s.exited = true → s.cont = [] := by
  obtain ⟨e, he, -, hfr⟩ := runT_end' (M := M) hM hT0 hm hT h4
  exact codedS_exc he hfr

include hM hT0 hm hT h4 in
theorem gemmST_ne_nil {k : Nat} {s : TSt} (h : gemmST M T T0 m k = some s) (hk : k < endT T) : s.cont ≠ [] := by
  obtain ⟨e, he, hex, -⟩ := runT_end' (M := M) hM hT0 hm hT h4
  rw [gemmST_eq] at h
  cases hr : runT M T T0 m k with
  | none => rw [hr] at h; simp at h
  | some c =>
    rw [hr] at h
    unfold runT at he hr
    rw [show endT T = k + ((endT T - k - 1) + 1) by omega, Sol.Tc.SymTc.cstepN_add, hr] at he
    simp only [Option.bind_some, cstepN] at he
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    intro hc
    simp only at hc
    subst hc
    obtain ⟨fr, regs, ex⟩ := c
    cases fr with
    | nil => simp [ctstep] at he
    | cons f fs =>
      obtain ⟨_, _, _, _, hll⟩ := mapM_cons_some hl
      cases hll

/-- The kind at a place with an instruction at its head. -/
theorem kdT_instr {k : Nat} {i : Instr} (h : ∀ kd, kdF T k = some kd ↔ notable (kdOf i) = true ∧ kd = kdOf i) :
    (notable (kdOf i) = true ∧ kdT T k = kdOf i) ∨ (notable (kdOf i) = false ∧ kdT T k = .other) := by
  unfold kdT
  cases hn : notable (kdOf i)
  · right; refine ⟨rfl, ?_⟩
    cases hf : kdF T k with
    | none => rfl
    | some kd => have := ((h kd).mp hf).1; rw [hn] at this; cases this
  · left; refine ⟨rfl, ?_⟩
    rw [(h (kdOf i)).mpr ⟨hn, rfl⟩]; rfl

theorem notable_false {i : Instr} (h : notable (kdOf i) = false) :
    kdOf i ≠ .cpa ∧ kdOf i ≠ .commit ∧ kdOf i ≠ .stvsh ∧ kdOf i ≠ .stsh ∧ ∀ n, kdOf i ≠ .wait n := by
  revert h
  cases kdOf i <;> simp [notable]

end Tr

section Step
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
    iexT M T0 m s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decS T g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hcpa : ∀ (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt),
    TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k (fun _ => True) st →
    st.cont = .instr gi :: rest →
    kdOf gi.instr = .cpa → exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂ →
    sh₂.inflight = sh₁.inflight ++ [.asyncCopy (src i k) (dst i k) 16 16 i.val none])

include hM hT0 hm hT h4 hinstr hdec hcpa in
/-- What one step of thread `i` at place `k` of the T-tile run does. -/
theorem step_effects_T {i : Fin 128} {k : Nat} {st t' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hTv : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k (fun _ => True) st)
    (hrun : st.th.status = .running)
    (hshl : ∀ gi rest, st.cont = .instr gi :: rest → ShLoadAt L i.val (envV i) gi st.th sh)
    (hstep : sexec L i.val st sh = some (.next t' sh')) :
    k < endT T ∧
    TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (k + 1) (fun _ => True) t' ∧
    kdT T k ≠ .bar ∧
    t'.th.cpGroups = st.th.cpGroups + (if kdT T k = .commit then 1 else 0) ∧
    (t'.th.status = .running ∨ (k + 1 = endT T ∧ t'.th.status = .exited)) ∧
    sh'.bars = sh.bars ∧
    (kdT T k ≠ .stvsh → kdT T k ≠ .stsh → sh'.shared = sh.shared) ∧
    (kdT T k ≠ .cpa → kdT T k ≠ .commit → sh'.inflight = sh.inflight) ∧
    (kdT T k = .cpa → sh'.inflight = sh.inflight ++ [.asyncCopy (src i k) (dst i k) 16 16 i.val none]) ∧
    (kdT T k = .commit → sh'.inflight = sh.inflight.map (commitF i.val st.th.cpGroups)) ∧
    (∀ n, kdT T k = .wait n → ∀ op ∈ sh.inflight, ∀ s d n' k' g,
      op = .asyncCopy s d n' k' i.val (some g) → ¬ g + n < st.th.cpGroups) := by
  obtain ⟨s, hs, hcs, -⟩ := id hTv
  obtain ⟨hk, hkind⟩ := step_kinds_T hM hT0 hm hT h4 hs hcs hstep
  have hstep₀ : ∃ sh₀, sexec L i.val st { sh with global := M₀ } = some (.next t' sh₀) := by
    rcases hkind with ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, h⟩
    · exact ⟨_, h M₀⟩
    · exact h M₀
  obtain ⟨sh₀, h₀⟩ := hstep₀
  have hT' : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (k + 1) (fun _ => True) t' := by
    obtain ⟨ops, hT2, -, -⟩ := tinv_step (L := L) (tid := i.val) (envV := envV i) (M₀ := M₀)
      (R_env := R_env i) (K := K) (iexec := iexT M T0 m) (dec := decS T) (S := gemmST M T T0 m) (W_all := W_all i)
      (hnext := gemmST_next) (hend := gemmST_end hM hT0 hm hT h4) (hexc := gemmST_exc hM hT0 hm hT h4)
      (hdec := hdec i) (hinstr := hinstr i)
      hTv hrun (sh := { sh with global := M₀ }) (fun _ _ _ => rfl) hshl h₀
    exact tinv_mono hT2 (fun _ _ => trivial)
  refine ⟨hk, hT', ?_⟩
  rcases hkind with ⟨hkd, hth, hsh, -⟩ | ⟨gi, rest, th₁, hc, -, hkd, hok, hex, hth, -⟩
  · subst hsh
    have hkd' : kdT T k = .other := by unfold kdT; rw [hkd]; rfl
    rw [hkd']
    refine ⟨by decide, ?_, Or.inl (by rw [hth, hrun]), rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun n h => absurd h (by simp)⟩
    rw [hth]; simp
  · obtain ⟨hnb, -, -⟩ := okI_kd hok
    have hcg := exec_cpGroups hok hex
    -- the kind at the place
    have hk2 := kdT_instr hkd
    have hbar : kdT T k ≠ .bar := by
      rcases hk2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact hnb
      · decide
    have hcommit : kdT T k = .commit ↔ kdOf gi.instr = .commit := by
      rcases hk2 with ⟨-, h⟩ | ⟨hn, h⟩
      · rw [h]
      · rw [h]; exact ⟨fun h => Kd.noConfusion h, fun h => absurd h (notable_false hn).2.1⟩
    refine ⟨hbar, ?_, ?_, (exec_bars hok hex).1, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_,
      fun h1 => ?_, fun n h1 => ?_⟩
    · rw [hth]
      simp only [hcg]
      by_cases hcm : kdOf gi.instr = .commit
      · simp [hcommit.mpr hcm, commit_kd.mpr hcm]
      · have hc1 : isCommitI gi.instr = false := by
          cases h : isCommitI gi.instr
          · rfl
          · exact absurd (commit_kd.mp h) hcm
        have hc2 : kdT T k ≠ .commit := fun h => hcm (hcommit.mp h)
        simp only [hc1, hc2, if_false, Bool.false_eq_true]
    · by_cases hr : isRetI gi.instr = true
      · have hret : gi.instr = .ret := ret_of_isRet hr
        rw [hret] at hex
        obtain ⟨-, hst, -⟩ := exec_ret_effect hex
        right
        have hex' : t'.th.status = .exited := by rw [hth]; exact hst
        refine ⟨?_, hex'⟩
        obtain ⟨s', hs', -, -, -, hexit, -⟩ := hT'
        have hc' := gemmST_exc hM hT0 hm hT h4 _ _ hs' (hexit hex')
        by_contra hne
        exact gemmST_ne_nil hM hT0 hm hT h4 hs' (by omega) hc'
      · left
        rw [hth]
        simp only
        rw [exec_status hok (by simpa using hr) hex, hrun]
    · rcases hk2 with ⟨-, h⟩ | ⟨hn, -⟩
      · rw [h] at h1 h2; exact exec_shared hok h1 h2 hex
      · exact exec_shared hok (notable_false hn).2.2.1 (notable_false hn).2.2.2.1 hex
    · rcases hk2 with ⟨-, h⟩ | ⟨hn, -⟩
      · rw [h] at h1 h2; exact exec_inflight hok h1 h2 hex
      · exact exec_inflight hok (notable_false hn).1 (notable_false hn).2.1 hex
    · rcases hk2 with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h] at h1; exact hcpa i k st sh th₁ sh' gi rest hTv hc h1 hex
      · rw [h] at h1; cases h1
    · have hgi : gi.instr = .cpAsyncCommit := kd_commit (hcommit.mp h1)
      rw [hgi] at hex
      exact exec_commit hex
    · rcases hk2 with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h] at h1
        have hgi : gi.instr = .cpAsyncWait n := kd_wait h1
        rw [hgi] at hex
        exact exec_wait hex
      · rw [h] at h1; cases h1

end Step

end Sol.TcAnyM.ThreadM
