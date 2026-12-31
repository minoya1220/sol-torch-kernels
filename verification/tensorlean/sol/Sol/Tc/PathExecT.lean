import Sol.Tc.WarpTc
import Sol.PathExecL

/-! # A path executor with tensor-core instructions (`pathExecT`)

`pathExecT` is `Sol.pathExecL` with cases for `ldmatrix`, `mma.sync` and `cp.async`: at each, the
occurrence comes from the key register (`occOf`, a constant there), and the terms the derivation
records (the row address; the A, B and C registers; the copy's addresses and size) must be the ones
the table `T` lists for the site and occurrence. Everything else goes to the fork's certifier as
before. `pathExecT_sound` gives the `SymStmtT` derivation `CTAAuxSound.ofTc` takes, given that each
table term evaluates to the valuation's item. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.Summary

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Read footprints only grow -/

theorem symStmtT_mono_reads {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {K : Nat → Option Nat} {R₁ R₂ : Nat → Width → Prop} (hsub : ∀ a w, R₁ a w → R₂ a w)
    {r₀ r₁ : SymRegs} {s : Stmt} {ws : List SymGlobalWrite} {e : Bool}
    (h : SymStmtT L tid envV M₀ R₁ K r₀ s r₁ ws e) : SymStmtT L tid envV M₀ R₂ K r₀ s r₁ ws e := by
  induction h with
  | skip r => exact .skip r
  | instr_pure a b c d f g i j hstep =>
    exact .instr_pure a b c d f g i j (fun th th' sh sh' hr hb hs hreads he =>
      hstep th th' sh sh' hr hb hs (fun a w hra => hreads a w (hsub a w hra)) he)
  | instr_shfl a b c => exact .instr_shfl a b c
  | instr_ldsh a b c => exact .instr_ldsh a b c
  | instr_stsh a b c d => exact .instr_stsh a b c d
  | instr_ldvsh a b c => exact .instr_ldvsh a b c
  | instr_stshw a b c d => exact .instr_stshw a b c d
  | instr_bar a b => exact .instr_bar a b
  | instr_ldm a b c d => exact .instr_ldm a b c d
  | instr_mma a b c d f g => exact .instr_mma a b c d f g
  | instr_cpa a b c d f g hfoot =>
    exact .instr_cpa a b c d f g (fun th p hr hb hp hal z hz j hj => hsub _ _ (hfoot th p hr hb hp hal z hz j hj))
  | instr_ret a => exact .instr_ret a
  | instr_st => apply SymStmtT.instr_st <;> assumption
  | instr_st8 => apply SymStmtT.instr_st8 <;> assumption
  | instr_stv => apply SymStmtT.instr_stv <;> assumption
  | seq hexit _ _ ih1 ih2 => exact .seq hexit ih1 ih2
  | ite_true h _ ih => exact .ite_true h ih
  | ite_false h _ ih => exact .ite_false h ih
  | ite_merge a b c d f g _ _ ih1 ih2 => exact .ite_merge a b c d f g ih1 ih2
  | doWhile_base h _ ih => exact .doWhile_base h ih
  | doWhile_step h _ _ ih1 ih2 => exact .doWhile_step h ih1 ih2
  | weaken a b _ ih => exact .weaken a b ih

/-! ## Result registers on the certifier's register state -/

/-- `setTc` on the certifier's registers. -/
def setTcP (pr : PureRegs) (site role n : Nat) (ds : List (Reg B32)) : PureRegs :=
  ds.zipIdx.foldl (fun p (d, j) => p.set B32 d.idx (.var (tcVar site role j n))) pr

theorem setTcP_get_gen (site role n : Nat) :
    ∀ (ds : List (Reg B32)) (k : Nat) (pr : PureRegs) (S : SymRegs),
      (∀ τ i, pr.toSymRegs.get τ i = S.get τ i) →
      ∀ τ i, ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (tcVar site role j n))) pr).toSymRegs.get τ i =
        ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (tcVar site role j n))) S).get τ i
  | [], _, _, _, h => h
  | d :: ds, k, pr, S, h => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    apply setTcP_get_gen site role n ds (k + 1)
    intro τ i
    rw [PureRegs.toSymRegs_set_get, SymRegs.get_set, SymRegs.get_set, h]

theorem setTcP_get (pr : PureRegs) (site role n : Nat) (ds : List (Reg B32)) (τ : Ty) (i : Nat) :
    (setTcP pr site role n ds).toSymRegs.get τ i = (setTc pr.toSymRegs site role n ds).get τ i :=
  setTcP_get_gen site role n ds 0 pr pr.toSymRegs (fun _ _ => rfl) τ i

theorem setTcP_base_gen (site role n : Nat) :
    ∀ (ds : List (Reg B32)) (k : Nat) (pr : PureRegs),
      ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (tcVar site role j n))) pr).base = pr.base
  | [], _, _ => rfl
  | d :: ds, k, pr => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [setTcP_base_gen site role n ds (k + 1)]; rfl

/-- `setVars` on the certifier's registers. -/
def setVarsP (pr : PureRegs) (f : Nat → Var) (ds : List (Reg B32)) : PureRegs :=
  ds.zipIdx.foldl (fun p (d, j) => p.set B32 d.idx (.var (f j))) pr

theorem setVarsP_get_gen (f : Nat → Var) :
    ∀ (ds : List (Reg B32)) (k : Nat) (pr : PureRegs) (S : SymRegs),
      (∀ τ i, pr.toSymRegs.get τ i = S.get τ i) →
      ∀ τ i, ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (f j))) pr).toSymRegs.get τ i =
        ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (f j))) S).get τ i
  | [], _, _, _, h => h
  | d :: ds, k, pr, S, h => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    apply setVarsP_get_gen f ds (k + 1)
    intro τ i
    rw [PureRegs.toSymRegs_set_get, SymRegs.get_set, SymRegs.get_set, h]

theorem setVarsP_base_gen (f : Nat → Var) :
    ∀ (ds : List (Reg B32)) (k : Nat) (pr : PureRegs),
      ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (f j))) pr).base = pr.base
  | [], _, _ => rfl
  | d :: ds, k, pr => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [setVarsP_base_gen f ds (k + 1)]; rfl

/-! ## Instructions that change no register -/

/-- An unguarded vector store to shared memory (such as a buffer's zero fill), `cp.async`'s
commit, or its wait: no register change and no global write. -/
def noRegKind : Instr → Bool
  | .stv .shared .. | .cpAsyncCommit | .cpAsyncWait _ => true
  | _ => false

def isNoRegI (gi : GInstr) : Bool := gi.guard.isNone && noRegKind gi.instr

theorem exec_noReg_next {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : noRegKind i = true)
    (h : exec L tid i th sh = .next th' sh') : th'.regs = th.regs ∧ th'.status = th.status := by
  unfold noRegKind at hi
  split at hi
  · simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    all_goals (injection h with h1 h2; subst h1; exact ⟨rfl, rfl⟩)
  · simp only [exec] at h
    injection h with h1 h2; subst h1; exact ⟨rfl, rfl⟩
  · simp only [exec] at h
    split_ifs at h
    injection h with h1 h2; subst h1; exact ⟨rfl, rfl⟩
  · cases hi

/-- The derivation for such an instruction: registers unchanged, no global write. -/
theorem symStmtT_noReg {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r : SymRegs} {gi : GInstr}
    (h : isNoRegI gi = true) : SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] false := by
  unfold isNoRegI at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hguard, hi⟩ := h
  have hne : ∀ {j : Instr}, noRegKind j = true → (∀ tgt, j ≠ .bra tgt) ∧ (∀ mode d p a b c m, j ≠ .shfl mode d p a b c m) ∧
      (∀ sy a b, j ≠ .bar sy a b) ∧ (∀ t w a v, j ≠ .st .shared t w a v) ∧
      (∀ t d a, j ≠ .ld .shared t .w32 d a) ∧ isTcI j = false ∧ j.mayWriteGlobal = false := by
    intro j hj
    unfold noRegKind at hj
    split at hj <;> first | (cases hj; done) | (refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> intros <;> intro h <;> cases h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hne hi
  refine .instr_pure h1 h2 h3 h4 h5 h6 h7 rfl ?_
  intro th th' sh sh' hr _ hst _ hge
  rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
  · have hn := exec_noReg_next hi he
    have hst1 : th'.status = .running :=
      (execG_status_eq (fun _ _ he2 => (exec_noReg_next hi he2).2) hge).trans hst
    refine ⟨?_, by rw [hst1]; simp⟩
    rw [hregs, hn.1]; exact hr
  · rw [hguard] at hgf; cases hgf

/-! ## Occurrences and the table -/

/-- The occurrence at `site` for registers `pr`: 0 where `K` keys nothing, else the key register's
value where it is a constant. -/
def occOf (K : Nat → Option Nat) (pr : PureRegs) (site : Nat) : Option Nat :=
  match K site with
  | none => some 0
  | some k => match pr.get B32 k with
    | .const z => if 0 ≤ z then some z.toNat else none
    | _ => none

theorem occOf_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {pr : PureRegs}
    {site n : Nat} (h : occOf K pr site = some n) : OccIs envV M₀ K site pr.toSymRegs n := by
  unfold occOf at h
  unfold OccIs
  cases hK : K site with
  | none => rw [hK] at h; simp at h; simp [h]
  | some k =>
    rw [hK] at h
    dsimp only at h ⊢
    rw [PureRegs.toSymRegs_get]
    split at h
    · rename_i z hz
      split_ifs at h with hz0
      cases h
      rw [hz]
      simp [SymTerm.evalVal, Int.toNat_of_nonneg hz0]
    · cases h

/-- The terms the derivation must record at each tensor-core site and occurrence. -/
structure TcCfg where
  K : Nat → Option Nat := fun _ => none
  /-- `ldmatrix`: its row address. -/
  ldm : List ((Nat × Nat) × SymTerm) := []
  /-- `mma.sync`: its A, B and C registers' terms. -/
  mma : List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) := []
  /-- `cp.async`: its shared address, its global address, and its source size (a constant). -/
  cpa : List ((Nat × Nat) × SymTerm × SymTerm × Int) := []
  /-- vector `ld.shared`: its address, by site. -/
  ldv : List (Nat × SymTerm) := []
  /-- `st.shared` wider or narrower than 32 bits: its address and value, by site. -/
  stw : List (Nat × SymTerm × SymTerm) := []

/-- The listed terms are the registers' terms, register by register. -/
def regsEq (pr : PureRegs) (rs : List (Reg B32)) (ts : List SymTerm) : Bool :=
  rs.length == ts.length && (rs.zip ts).all fun (x, t) => symTermEq (pr.get B32 x.idx) t

theorem regsEq_get {pr : PureRegs} {rs : List (Reg B32)} {ts : List SymTerm} (h : regsEq pr rs ts = true) :
    ∀ (j : Nat) (x : Reg B32), rs[j]? = some x → ∃ t, ts[j]? = some t ∧ pr.get B32 x.idx = t := by
  unfold regsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro j x hj
  have hjl : j < rs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : j < ts.length := hlen ▸ hjl
  refine ⟨ts[j], List.getElem?_eq_getElem hjt, ?_⟩
  have hx : rs[j] = x := (List.getElem?_eq_some_iff.mp hj).2
  have hmem : (rs[j], ts[j]) ∈ rs.zip ts := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hjl, hjt], by simp⟩
  have := hall _ hmem
  rw [← hx]
  exact (symTermEq_iff _ _).mp this

/-- The 16-bit cells a `cp.async` of `z` source bytes reads, from the global address `S`. -/
def cpaReads (S : SymTerm) (z : Int) : List SymGlobalRead :=
  (List.range (z.toNat / 2)).map fun j => ⟨.const 1, vecCellTerm S ⟨.b, .w16⟩ j, .w16⟩

/-- The executor's case for a tensor-core instruction, `none` if anything is off. -/
def tcCase (T : TcCfg) (defV : Var → Bool) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  match gi.guard, gi.instr with
  | none, .ldmatrix _ ds a => do
    let n ← occOf T.K pr gi.site
    let A ← T.ldm.lookup (gi.site, n)
    if isTotalInt defV (pr.addr a) && symTermEq (pr.addr a) A then
      some ⟨setTcP pr gi.site 4 n ds, [], [], [], [], false⟩ else none
  | none, .mmaSync _ _ d a b c _ => do
    let n ← occOf T.K pr gi.site
    let (As, Bs, Cs) ← T.mma.lookup (gi.site, n)
    if regsEq pr a As && regsEq pr b Bs && regsEq pr c Cs then
      some ⟨setTcP pr gi.site 6 n d, [], [], [], [], false⟩ else none
  | none, .cpAsync dA sA _ (some o) => do
    let n ← occOf T.K pr gi.site
    let (Dt, St, z) ← T.cpa.lookup (gi.site, n)
    if isTotalInt defV (pr.addr dA) && symTermEq (pr.addr dA) Dt && isTotalInt defV (pr.addr sA) &&
        symTermEq (pr.addr sA) St && symTermEq (pr.opnd o) (.const z) then
      some ⟨pr, [], cpaReads St z, [⟨St, .w16, z.toNat / 2⟩], [], false⟩ else none
  | _, _ => none

/-- A vector `ld.shared` into 32-bit registers, or an `st.shared` of a width other than 32 bits. -/
def isShvI (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
    | .ldv .shared _ .w32 _ _ => true
    | .st .shared _ w _ _ => w != .w32
    | _ => false

/-- The executor's cases for those, where `T` lists the site with the same terms. -/
def shvCase (T : TcCfg) (defV : Var → Bool) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  match gi.guard, gi.instr with
  | none, .ldv .shared _ .w32 ds a => do
    let A ← T.ldv.lookup gi.site
    if isTotalInt defV (pr.addr a) && symTermEq (pr.addr a) A then
      some ⟨setVarsP pr (ldvVar gi.site) ds, [], [], [], [], false⟩ else none
  | none, .st .shared _ _ a v => do
    let (A, V) ← T.stw.lookup gi.site
    if isTotalInt defV (pr.addr a) && symTermEq (pr.addr a) A && symTermEq (pr.opnd v) V then
      some ⟨pr, [], [], [], [], false⟩ else none
  | _, _ => none

/-! ## Soundness of the tensor-core cases -/

theorem isTotalInt_mono' {d₁ d₂ : Var → Bool} (h : ∀ v, d₁ v = true → d₂ v = true) :
    ∀ x : SymTerm, isTotalInt d₁ x = true → isTotalInt d₂ x = true
  | .const _, _ => rfl
  | .unknown, h' => by simp [isTotalInt] at h'
  | .var v, hv => h v hv
  | .app1 f a, ha => by
    simp only [isTotalInt, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, isTotalInt_mono' h a ha.2⟩
  | .app2 f a b, hab => by
    simp only [isTotalInt, Bool.and_eq_true] at hab ⊢
    exact ⟨⟨hab.1.1, isTotalInt_mono' h a hab.1.2⟩, isTotalInt_mono' h b hab.2⟩
  | .app3 f a b c, habc => by
    simp only [isTotalInt, Bool.and_eq_true] at habc ⊢
    exact ⟨⟨⟨habc.1.1.1, isTotalInt_mono' h a habc.1.1.2⟩, isTotalInt_mono' h b habc.1.2⟩, isTotalInt_mono' h c habc.2⟩

/-- A cell of a vector at a total-int address term: its address, without wrap. -/
theorem vecCell_evalVal {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {defVar : Var → Bool}
    (hvar : DefTotalInt envV defVar) {S : SymTerm} (htot : isTotalInt defVar S = true) {p : Nat}
    (hS : S.evalVal envV M₀ = some (.int p)) {t : ITy} {j : Nat} (hlt : p + j * t.width.bytes < 2 ^ 64) :
    (vecCellTerm S t j).evalVal envV M₀ = some (.int (p + j * t.width.bytes)) := by
  unfold vecCellTerm
  by_cases hj0 : j = 0
  · subst hj0; simpa using hS
  · simp only [hj0, ↓reduceIte]
    have hA_eval : S.eval (envIntOf envV) = some (p : ℤ) := by
      obtain ⟨z, hz, he⟩ := evalVal_eq_eval_of_isIntOnly hvar.toDefIntSound (isIntOnly_of_isTotalInt htot) hS
      injection hz with hz
      subst hz
      exact he
    have hmk_eval : (SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) S (.const (j * t.width.bytes))).eval (envIntOf envV) =
        some ((p + j * t.width.bytes : Nat) : ℤ) := by
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)]
      simp only [SymTerm.eval, hA_eval, Option.bind_eq_bind, Option.bind_some, Fn2.eval,
        IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.map_some, Width.bits]
      congr 1
      have hcast : ((p : ℤ) + (j : ℤ) * (t.width.bytes : ℤ)) = ((p + j * t.width.bytes : Nat) : ℤ) := by
        push_cast; rfl
      rw [hcast]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    exact SymTerm.evalVal_of_eval M₀ (fun _ _ h => envIntOf_some h)
      (fun _ _ _ h => by simp [envIntOf] at h) _ hmk_eval

variable {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}

theorem tcCase_sound (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {envV : Var → Option (Val 𝕜)} (henv : EnvExtends L E.ntid c i_th envV) {T : TcCfg}
    (hldmT : ∀ key A, T.ldm.lookup key = some A → A.evalVal envV M₀ = envV (tcVar key.1 5 0 key.2))
    (hmmaT : ∀ key As Bs Cs, T.mma.lookup key = some (As, Bs, Cs) →
      (∀ (j : Nat) t, As[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 7 j key.2)) ∧
      (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 8 j key.2)) ∧
      (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 9 j key.2)))
    (hcpaT : ∀ key Dt St z, T.cpa.lookup key = some (Dt, St, z) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      envV (tcVar key.1 12 0 key.2) = some (.int z))
    {pr : PureRegs} {gi : GInstr} {res : PureExecResult}
    (h : tcCase T (paramSpecIntVar ps) pr gi = some res)
    (hstv : ∀ b ∈ res.stvBases, ∀ p : Nat,
      b.addr.evalVal envV M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) :
    SymStmtT (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads) T.K
      pr.toSymRegs (.instr gi) res.regs.toSymRegs res.writes res.mayExit := by
  have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true := paramSpecIntVar_le_defIntVar hps
  have hvar : DefTotalInt envV (defIntVar E) := defTotalInt_of_extends hL henv
  have htr : ∀ x, isTotalInt (paramSpecIntVar ps) x = true → isTotalInt (defIntVar E) x = true :=
    isTotalInt_mono' hmono
  unfold tcCase at h
  split at h
  · -- ldmatrix
    rename_i tr ds a hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, A, hA, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hatot, hAeq⟩ := hc
    have hAe : pr.addr a = A := (symTermEq_iff _ _).mp hAeq
    have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hatot
    have hs := SymStmtT.instr_ldm (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn)
      (fun th p hr hbase hp => by
        rw [← hldmT _ _ hA, ← hAe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hatot' hp)
    refine SymStmtT.weaken ?_ (fun rf hrf τ k => ?_) hs
    · show (setTcP pr gi.site 4 n ds).base = (setTc pr.toSymRegs gi.site 4 n ds).base
      rw [setTc_base]; exact setTcP_base_gen _ _ _ ds 0 pr
    · have := hrf τ k
      rwa [setTcP_get]
  · -- mma.sync
    rename_i sp ty d a b cc f hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, ⟨As, Bs, Cs⟩, hT, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨ha, hb⟩, hcc⟩ := hc
    obtain ⟨hA, hB, hC⟩ := hmmaT _ _ _ _ hT
    have conv : ∀ (rs : List (Reg B32)) (ts : List SymTerm) (role : Nat), regsEq pr rs ts = true →
        (∀ (j : Nat) t, ts[j]? = some t → t.evalVal envV M₀ = envV (tcVar gi.site role j n)) →
        ∀ (j : Nat) (x : Reg B32), rs[j]? = some x →
          (pr.toSymRegs.get B32 x.idx).evalVal envV M₀ = envV (tcVar gi.site role j n) := by
      intro rs ts role heq hts j x hj
      obtain ⟨t, ht, hget⟩ := regsEq_get heq j x hj
      rw [PureRegs.toSymRegs_get, hget]; exact hts j t ht
    have hs := SymStmtT.instr_mma (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn)
      (conv a As 7 ha hA) (conv b Bs 8 hb hB) (conv cc Cs 9 hcc hC)
    refine SymStmtT.weaken ?_ (fun rf hrf τ k => ?_) hs
    · show (setTcP pr gi.site 6 n d).base = (setTc pr.toSymRegs gi.site 6 n d).base
      rw [setTc_base]; exact setTcP_base_gen _ _ _ d 0 pr
    · have := hrf τ k
      rwa [setTcP_get]
  · -- cp.async
    rename_i dA sA size o hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, ⟨Dt, St, z⟩, hT, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hdtot, hDeq⟩, hstot⟩, hSeq⟩, hOeq⟩ := hc
    have hDe : pr.addr dA = Dt := (symTermEq_iff _ _).mp hDeq
    have hSe : pr.addr sA = St := (symTermEq_iff _ _).mp hSeq
    have hOe : pr.opnd o = .const z := (symTermEq_iff _ _).mp hOeq
    obtain ⟨hDv, hSv, hZv⟩ := hcpaT _ _ _ _ hT
    have hdtot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr dA) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hdtot
    have hstot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr sA) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hstot
    have hsrcE : ∀ (th : Thread 𝕜) (p : Nat), pr.toSymRegs.DescribesVal envV M₀ th.regs →
        pr.toSymRegs.BaseReadsVal envV M₀ th → th.addr? sA = some p → St.evalVal envV M₀ = some (.int p) := by
      intro th p hr hbase hp
      rw [← hSe, ← PureRegs.toSymRegs_addr]
      exact addr_evalVal_of_totalInt (sp := .global) hvar hr hbase hstot' hp
    refine SymStmtT.instr_cpa (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn) ?_ ?_ ?_ ?_
    · intro th p hr hbase hp
      rw [← hDv, ← hDe, ← PureRegs.toSymRegs_addr]
      exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hdtot' hp
    · intro th p hr hbase hp
      rw [← hSv]; exact hsrcE th p hr hbase hp
    · rw [hZv, PureRegs.toSymRegs_opnd, hOe]; rfl
    · intro th p hr hbase hp hal z' hz' j hj
      rw [PureRegs.toSymRegs_opnd, hOe] at hz'
      simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hz'
      subst hz'
      have hSp := hsrcE th p hr hbase hp
      have hjlt : j < z.toNat / 2 := by omega
      have hp64 : p < 2 ^ 64 := by
        have := PtxSem.Symbolic.Reconstruct.StepVal.thread_addr?_lt (w := .w64) hp
        exact this
      have hno := hstv ⟨St, .w16, z.toNat / 2⟩ (List.mem_singleton_self _) p hSp hp64 j hjlt
      refine ⟨⟨.const 1, vecCellTerm St ⟨.b, .w16⟩ j, .w16⟩, ?_, rfl, ?_, rfl, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjlt, rfl⟩
      · have hStot : isTotalInt (defIntVar E) St = true := by rw [← hSe]; exact htr _ hstot
        have := vecCell_evalVal (t := ⟨.b, .w16⟩) (j := j) hvar hStot hSp hno
        simpa [Width.bytes, Nat.mul_comm] using this
      · simp only [Width.bytes]; omega
  · cases h

/-! ## The executor -/

theorem shvCase_sound (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {envV : Var → Option (Val 𝕜)} (henv : EnvExtends L E.ntid c i_th envV) {T : TcCfg}
    (hldvT : ∀ site A, T.ldv.lookup site = some A → A.evalVal envV M₀ = envV (.warpValue site 2 1))
    (hstwT : ∀ site A V, T.stw.lookup site = some (A, V) →
      A.evalVal envV M₀ = envV (.warpValue site 3 1) ∧ V.evalVal envV M₀ = envV (.warpValue site 3 0))
    {pr : PureRegs} {gi : GInstr} {res : PureExecResult}
    (h : shvCase T (paramSpecIntVar ps) pr gi = some res) :
    SymStmtT (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads) T.K
      pr.toSymRegs (.instr gi) res.regs.toSymRegs res.writes res.mayExit := by
  have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true := paramSpecIntVar_le_defIntVar hps
  have hvar : DefTotalInt envV (defIntVar E) := defTotalInt_of_extends hL henv
  have htr : ∀ x, isTotalInt (paramSpecIntVar ps) x = true → isTotalInt (defIntVar E) x = true :=
    isTotalInt_mono' hmono
  unfold shvCase at h
  split at h
  · -- vector ld.shared
    rename_i t ds a hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hatot, hAeq⟩ := hc
    have hAe : pr.addr a = A := (symTermEq_iff _ _).mp hAeq
    have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hatot
    have hs := SymStmtT.instr_ldvsh (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard
      (fun th p hr hbase hp => by
        rw [← hldvT _ _ hA, ← hAe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hatot' hp)
    refine SymStmtT.weaken ?_ (fun rf hrf τ k => ?_) hs
    · show (setVarsP pr (ldvVar gi.site) ds).base = (setVars pr.toSymRegs (ldvVar gi.site) ds).base
      rw [show (setVars pr.toSymRegs (ldvVar gi.site) ds).base = pr.toSymRegs.base from setVars_base_gen _ ds 0 _]
      exact setVarsP_base_gen _ ds 0 pr
    · have := hrf τ k
      rwa [show (setVarsP pr (ldvVar gi.site) ds).toSymRegs.get τ k =
        (setVars pr.toSymRegs (ldvVar gi.site) ds).get τ k from
        setVarsP_get_gen _ ds 0 pr pr.toSymRegs (fun _ _ => rfl) τ k]
  · -- st.shared of another width
    rename_i t w a v hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨A, V⟩, hT, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hatot, hAeq⟩, hVeq⟩ := hc
    have hAe : pr.addr a = A := (symTermEq_iff _ _).mp hAeq
    have hVe : pr.opnd v = V := (symTermEq_iff _ _).mp hVeq
    have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hatot
    obtain ⟨hAv, hVv⟩ := hstwT _ _ _ hT
    exact SymStmtT.instr_stshw (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard
      (fun th p hr hbase hp => by
        rw [← hAv, ← hAe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hatot' hp)
      (by rw [PureRegs.toSymRegs_opnd, hVe]; exact hVv)
  · cases h

/-- `pathExecL` with the tensor-core cases. -/
def pathExecT (fuel : Nat) (D : ExecCfg) (T : TcCfg) (block : Dim3) (ps : List ParamSpec)
    (rm : SymTerm → SymTerm) (dec : SymTerm → Option Bool) (pr : PureRegs) :
    Stmt → Option PureExecResult
  | .skip => pureExecStmtD D block ps pr .skip
  | .instr gi =>
    if isNoRegI gi then some ⟨pr, [], [], [], [], false⟩
    else if isShvI gi then shvCase T (paramSpecIntVar ps) pr gi
    else if isTcI gi.instr then tcCase T (paramSpecIntVar ps) pr gi
    else (pureExecStmtD D block ps pr (.instr gi)).map fun r => { r with regs := Sol.mapRegs rm r.regs }
  | .seq s₁ s₂ => do
    let o₁ ← pathExecT fuel D T block ps rm dec pr s₁
    let o₂ ← pathExecT fuel D T block ps rm dec o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match dec (pr.guard c) with
    | some true => pathExecT fuel D T block ps rm dec pr s₁
    | some false => pathExecT fuel D T block ps rm dec pr s₂
    | none => if tcFreeS (.ite c s₁ s₂) then pureExecStmtD D block ps pr (.ite c s₁ s₂) else none
  | .doWhile b c =>
    Sol.loopL (fun p => pathExecT fuel D T block ps rm dec p b) (fun r => dec (r.guard c)) fuel pr

theorem loopLT_sound {Lc : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {K : Nat → Option Nat}
    {b : Stmt} {cg : Guard} {dec : SymTerm → Option Bool} {f : PureRegs → Option PureExecResult}
    (hdec : ∀ g bb, dec g = some bb → g.evalVal envV M₀ = some (.int (if bb then 1 else 0)))
    (hf : ∀ {pr : PureRegs} {res : PureExecResult}, f pr = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmtT Lc tid envV M₀ (readsFootprint envV M₀ res.reads) K
        pr.toSymRegs b res.regs.toSymRegs res.writes res.mayExit) :
    ∀ (n : Nat) {pr : PureRegs} {res : PureExecResult},
      Sol.loopL f (fun r => dec (r.guard cg)) n pr = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmtT Lc tid envV M₀ (readsFootprint envV M₀ res.reads) K
        pr.toSymRegs (.doWhile b cg) res.regs.toSymRegs res.writes res.mayExit
  | 0, pr, res, h, _, _, _ => by simp [Sol.loopL] at h
  | n + 1, pr, res, h, hfitM0, hstv, hite => by
    simp only [Sol.loopL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o, h1, hfin⟩ := h
    split_ifs at hfin with hex
    simp only [Bool.not_eq_true] at hex
    cases hd : dec (o.regs.guard cg) with
    | none => rw [hd] at hfin; cases hfin
    | some bb =>
      rw [hd] at hfin
      cases bb with
      | false =>
        cases hfin
        have hs := hf h1 hfitM0 hstv hite
        have hev := hdec _ false hd
        have hguard_eq : res.regs.toSymRegs.guard cg = res.regs.guard cg := res.regs.toSymRegs_guard cg
        rw [hex] at hs
        rw [hex]
        exact .doWhile_base (by rw [hguard_eq]; simpa using hev) hs
      | true =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfin
        obtain ⟨o₂, h2, hfin⟩ := hfin
        cases hfin
        have hs1 := hf h1
          (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
          (fun b hb => hstv b (List.mem_append_left _ hb))
          (fun g hg => hite g (List.mem_append_left _ hg))
        have hs2 := loopLT_sound hdec hf n h2
          (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
          (fun b hb => hstv b (List.mem_append_right _ hb))
          (fun g hg => hite g (List.mem_append_right _ hg))
        have hev := hdec _ true hd
        have hguard_eq : o.regs.toSymRegs.guard cg = o.regs.guard cg := o.regs.toSymRegs_guard cg
        rw [hex] at hs1
        exact .doWhile_step (by rw [hguard_eq]; simpa using hev)
          (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
          (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)

theorem pathExecT_sound {fuel : Nat} {D : ExecCfg} {T : TcCfg} {rm : SymTerm → SymTerm}
    {dec : SymTerm → Option Bool}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {envV : Var → Option (Val 𝕜)} (henv : EnvExtends L E.ntid c i_th envV)
    (hshfl : ∀ site T, D.shfls.lookup site = some T → T.evalVal envV M₀ = envV (.warpValue site 1 0))
    (hldsh : ∀ site A, D.ldsh.lookup site = some A → A.evalVal envV M₀ = envV (.warpValue site 2 1))
    (hstsh : ∀ site A V, D.stsh.lookup site = some (A, V) →
      A.evalVal envV M₀ = envV (.warpValue site 3 1) ∧ V.evalVal envV M₀ = envV (.warpValue site 3 0))
    (hldmT : ∀ key A, T.ldm.lookup key = some A → A.evalVal envV M₀ = envV (tcVar key.1 5 0 key.2))
    (hmmaT : ∀ key As Bs Cs, T.mma.lookup key = some (As, Bs, Cs) →
      (∀ (j : Nat) t, As[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 7 j key.2)) ∧
      (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 8 j key.2)) ∧
      (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 9 j key.2)))
    (hcpaT : ∀ key Dt St z, T.cpa.lookup key = some (Dt, St, z) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      envV (tcVar key.1 12 0 key.2) = some (.int z))
    (hldvT : ∀ site A, T.ldv.lookup site = some A → A.evalVal envV M₀ = envV (.warpValue site 2 1))
    (hstwT : ∀ site A V, T.stw.lookup site = some (A, V) →
      A.evalVal envV M₀ = envV (.warpValue site 3 1) ∧ V.evalVal envV M₀ = envV (.warpValue site 3 0))
    (hce : Sol.RegMapSound rm envV M₀)
    (hdec : ∀ g b, dec g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0))) :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pathExecT fuel D T block ps rm dec pr s = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmtT (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads) T.K
        pr.toSymRegs s res.regs.toSymRegs res.writes res.mayExit
  | .skip, pr, res, h, hfitM0, hstv, hite =>
    ofSymStmt T.K (pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h hfitM0 hstv hite) rfl
  | .instr gi, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecT] at h
    split_ifs at h with hsv hsh htc
    · cases h; exact symStmtT_noReg hsv
    · exact shvCase_sound hps hL c i_th henv hldvT hstwT h
    · exact tcCase_sound hps hL c i_th henv hldmT hmmaT hcpaT h hstv
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have hs := pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hr hfitM0 hstv hite
      have hs' := ofSymStmt T.K hs (by simp [tcFreeS, htc])
      exact SymStmtT.weaken (r₁ := r.regs.toSymRegs) rfl (fun rf hrf => Sol.describesVal_mapRegs hce r.regs rf hrf) hs'
  | .doWhile b cg, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecT] at h
    exact loopLT_sound hdec (fun h' => pathExecT_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh
      hstsh hldmT hmmaT hcpaT hldvT hstwT hce hdec h') fuel h hfitM0 hstv hite
  | .seq s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := pathExecT_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hldvT hstwT
      hce hdec h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := pathExecT_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hldvT hstwT
      hce hdec h2
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_right _ hb))
      (fun g hg => hite g (List.mem_append_right _ hg))
    refine .seq (fun he1 sw hmem _ _ => ?_)
      (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
      (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)
    have hemp : o₂.writes = [] := by
      rw [he1, Bool.true_and, Bool.not_eq_true'] at hbad
      exact List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false hbad)
    rw [hemp] at hmem; cases hmem
  | .ite cg s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecT] at h
    have hguard_eq : pr.toSymRegs.guard cg = pr.guard cg := pr.toSymRegs_guard cg
    cases hd : dec (pr.guard cg) with
    | none =>
      rw [hd] at h
      dsimp only at h
      split_ifs at h with hfree
      exact ofSymStmt T.K (pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h
        hfitM0 hstv hite) hfree
    | some b =>
      rw [hd] at h
      have hev := hdec _ b hd
      cases b with
      | true =>
        have hs := pathExecT_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hldvT hstwT
          hce hdec h hfitM0 hstv hite
        exact .ite_true (by rw [hguard_eq]; simpa using hev) hs
      | false =>
        have hs := pathExecT_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hldvT hstwT
          hce hdec h hfitM0 hstv hite
        exact .ite_false (by rw [hguard_eq]; simpa using hev) hs

end Sol.Tc.SymTc
