import Sol.TcAnyM.DrainM

/-! # The drains store the same global terms

A step's global writes come only from global stores. The drain's global stores have addresses and
values the renaming fixes, so the right run (`T0 + 3m` tiles) writes the same terms as the left run
(`T0` tiles), step for step. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StepVal

variable {m M : Nat}

/-- `n` steps, with the global writes in order. -/
def cstepNW (B : Stmt) (e : PureRegs → GInstr → Option PureExecResult) (d : SymTerm → Option Bool) :
    Nat → CSt → Option (CSt × List SymGlobalWrite)
  | 0, c => some (c, [])
  | n + 1, c => match ctstep B e d c with
    | some (c', r) => (cstepNW B e d n c').map fun x => (x.1, r.writes ++ x.2)
    | none => none

theorem cstepNW_fst {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ (n : Nat) (c : CSt), (cstepNW B e d n c).map Prod.fst = cstepN B e d n c
  | 0, c => rfl
  | n + 1, c => by
    simp only [cstepNW, cstepN]
    cases ctstep B e d c with
    | none => rfl
    | some x => obtain ⟨c', r⟩ := x; simp only [Option.map_map]; exact cstepNW_fst n c'

/-- A step's result: nothing written and no instruction at the head, or the instruction at the head ran. -/
theorem ctstep_res {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool}
    {c c' : CSt} {r : PureExecResult} (h : ctstep B e d c = some (c', r)) :
    (r.writes = [] ∧ ∀ f k gi, c.fr = f :: k → f.dec B ≠ some (.instr gi)) ∨
      ∃ f k gi, c.fr = f :: k ∧ f.dec B = some (.instr gi) ∧ e c.regs gi = some r := by
  unfold ctstep at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i k hfr
  split at h
  case h_7 hd =>
    split at h
    · cases h
    · unfold ctinstr at h
      split at h
      · cases h
      · rename_i r0 hr0
        refine Or.inr ⟨_, k, _, hfr, hd, ?_⟩
        split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
          (obtain ⟨-, rfl⟩ := h; exact hr0)
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
       refine Or.inl ⟨rfl, fun f' k' gi' hfr' hd' => ?_⟩
       rw [hfr] at hfr'; injection hfr' with e1 e2; subst e1; simp_all)
    | (split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        obtain ⟨-, rfl⟩ := h <;>
        (refine Or.inl ⟨rfl, fun f' k' gi' hfr' hd' => ?_⟩
         rw [hfr] at hfr'; injection hfr' with e1 e2; subst e1; simp_all))

/-- Not a global store. -/
def notGSt (gi : GInstr) : Bool := match gi.instr with
  | .st .global _ _ _ _ => false
  | .stv .global _ _ _ _ => false
  | _ => true

theorem shvCase_writes {T : TcCfg} {d : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shvCase T d pr gi = some r) : r.writes = [] := by
  unfold shvCase at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, -, h⟩ := h
    split_ifs at h; cases h; rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨AV, -, h⟩ := h
    split_ifs at h; cases h; rfl
  · cases h

theorem tcCase_writes {T : TcCfg} {d : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCase T d pr gi = some r) : r.writes = [] := by
  unfold tcCase at h
  split at h
  · cases h1 : occOf T.K pr gi.site <;> simp only [h1, Option.bind_eq_bind, Option.bind] at h
    · cases h
    rename_i n
    cases h2 : T.ldm.lookup (gi.site, n) <;> simp only [h2] at h
    · cases h
    split_ifs at h; cases h; rfl
  · cases h1 : occOf T.K pr gi.site <;> simp only [h1, Option.bind_eq_bind, Option.bind] at h
    · cases h
    rename_i n
    cases h2 : T.mma.lookup (gi.site, n) <;> simp only [h2] at h
    · cases h
    rename_i e
    obtain ⟨As, Bs, Cs⟩ := e
    dsimp only at h
    split_ifs at h; cases h; rfl
  · cases h1 : occOf T.K pr gi.site <;> simp only [h1, Option.bind_eq_bind, Option.bind] at h
    · cases h
    rename_i n
    cases h2 : T.cpa.lookup (gi.site, n) <;> simp only [h2] at h
    · cases h
    rename_i e
    obtain ⟨Dt, St, z⟩ := e
    dsimp only at h
    split_ifs at h; cases h; rfl
  · cases h

theorem shCase_writes {D : ExecCfg} {d : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shCase D d pr gi = some r) : r.writes = [] := by
  unfold shCase at h
  split at h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · cases h; rfl
  · cases h

theorem iexC_writes {T : TcCfg} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hn : notGSt gi = true)
    (h : iexC T pr gi = some r) : r.writes = [] := by
  unfold iexC pathExecT at h
  split_ifs at h
  · cases h; rfl
  · exact shvCase_writes h
  · exact tcCase_writes h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r0, h0, rfl⟩ := h
    show r0.writes = []
    unfold pureExecStmtD at h0
    split at h0
    · cases h0; exact shCase_writes ‹_›
    · obtain ⟨g, i, site, order, strong, sc⟩ := gi
      simp only [notGSt] at hn
      simp only at h0
      split at h0 <;> simp_all
      all_goals first
        | (cases h0; rfl)
        | (split_ifs at h0 <;> cases h0 <;> rfl)
        | (split at h0 <;> (try split_ifs at h0) <;> cases h0 <;> rfl)
        | skip

/-- A drain-checked global store is a checked vector store. -/
theorem instrDM_gst {s : List (Nat × SymTerm × SymTerm)} {a : PureRegs} {gi : GInstr}
    (h : instrDM s a gi = true) (hn : notGSt gi = false) : stvOKM a gi = true := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  cases i <;> (try cases ‹Space›) <;> simp only [notGSt] at hn
  all_goals (try (exact absurd hn (by decide)))
  all_goals
    simp only [instrDM, notStw, instrOKM, posOKM, ordOKM, locKindB, accOKM, incOKM, setpOKM, mulWOKM,
      addrOKM, tcResOKM, cpaOKM, Sol.TcAnyS.noRegOK, Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind,
      Sol.TcAnyS.barOK, accStepOK, accStepROK, ktIncOK, kt45OK, kt43OK, epiOKM, ord2OKM, locKind2B, packOKM,
      retOKM, ldvOKM, kt43DOK, stwOKM, Sol.Tc.SymTc.isTcI, stvOKM, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or,
      Bool.and_true, Bool.true_and] at h ⊢
  all_goals first | exact h | (simp at h) | skip

/-- A vector store's writes. -/
def stvWs (pr : PureRegs) {w : Width} (t : ITy) (x : Address (.bits .w64)) (vs : List (Operand (.bits w))) :
    List SymGlobalWrite :=
  vs.zipIdx.map fun (v, j) => ⟨.const 1, vecCellTermPure (pr.addr x) t j, t.width, pr.opnd v⟩

theorem iexC_stv_writes {T : TcCfg} {gi : GInstr} {t : ITy} {w : Width} {x : Address (.bits .w64)}
    {vs : List (Operand (.bits w))} (hg : gi.guard = none) (hi : gi.instr = .stv .global t w x vs) {pr : PureRegs}
    {r : PureExecResult} (h : iexC T pr gi = some r) : r.writes = stvWs pr t x vs := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg hi; subst hg hi
  unfold iexC Sol.Tc.SymTc.pathExecT at h
  simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Sol.Tc.SymTc.isTcI,
    Bool.false_eq_true, ite_false, pureExecStmtD, shCase, gInstrGuardTermPure, isTotalPred, Bool.and_true,
    Option.isNone_none, Bool.and_false] at h
  split_ifs at h
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h; rfl
  · simp at h

theorem stv_writes {T T' : TcCfg} {a b : PureRegs} {gi : GInstr} (hok : stvOKM a gi = true) (h : TripRel m a b)
    {r r' : PureExecResult} (ha : iexC T a gi = some r) (hb : iexC T' b gi = some r') : r.writes = r'.writes := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  simp only [stvOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨hg, hbase⟩, hok⟩ := hok
  have hbase' := Sol.TcAnyM.rn_fix_any hbase (768 * m)
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase', h.1]
  split at hok
  · rename_i t w x vs hi
    simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨hs, hA, hv⟩ := hok
    have hx : b.addr x = a.addr x := by
      rw [← addr_agree hbs x (agree_rnR h (srcsPlainM_of hs)), addr_rn hL.inj hL.initReg,
        Sol.TcAnyM.rn_fix_any hA _]
    have hvs : ∀ v ∈ vs, b.opnd v = a.opnd v := by
      intro v hmem
      obtain ⟨hp, hf⟩ := hv v hmem
      rw [← opnd_agree hbs v (agree_rnR h (srcsPlainM_of hp)), opnd_rn hL.inj hL.initReg,
        Sol.TcAnyM.rn_fix_any hf _]
    rw [iexC_stv_writes hg hi ha, iexC_stv_writes hg hi hb]
    unfold stvWs
    apply List.map_congr_left
    intro p hp
    obtain ⟨v, j⟩ := p
    have hm : v ∈ vs := (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _
    simp only [hx, hvs v hm]
  · cases hok

/-- Two related steps write alike, if the head instruction's two runs do. -/
theorem step_writes {B : Stmt} {e₁ e₂ : PureRegs → GInstr → Option PureExecResult} {d₁ d₂ : SymTerm → Option Bool}
    {R : PureRegs → PureRegs → Prop} {a b a' b' : CSt} {ra rb : PureExecResult} (h : CRel R a b)
    (ha : ctstep B e₁ d₁ a = some (a', ra)) (hb : ctstep B e₂ d₂ b = some (b', rb))
    (hP : ∀ f k gi, a.fr = f :: k → f.dec B = some (.instr gi) → ∀ r r', e₁ a.regs gi = some r →
      e₂ b.regs gi = some r' → r.writes = r'.writes) : ra.writes = rb.writes := by
  have hfr := h.1
  rcases ctstep_res ha with ⟨wa, na⟩ | ⟨f, k, gi, hf, hd, hr⟩ <;>
    rcases ctstep_res hb with ⟨wb, nb⟩ | ⟨f', k', gi', hf', hd', hr'⟩
  · rw [wa, wb]
  · rw [← hfr] at hf'; exact absurd hd' (na _ _ _ hf')
  · rw [hfr] at hf; exact absurd hd (nb _ _ _ hf)
  · rw [hfr, hf'] at hf
    injection hf with e1 e2
    subst e1
    rw [hd'] at hd
    injection hd with e3
    injection e3 with e4
    subst e4
    rw [← hfr] at hf'
    exact hP _ _ _ hf' hd' _ _ hr hr'

theorem drain_writesP {s : List (Nat × SymTerm × SymTerm)} {T0 : Nat} {a b : CSt} (hW : stepDM s T0 a = true)
    (h : CRel (TripRel m) a b) :
    ∀ f k gi, a.fr = f :: k → f.dec Sol.Tc.Gemm.body = some (.instr gi) → ∀ r r',
      iexC (TLy M s) a.regs gi = some r → iexC (TLy M (stwExt m s)) b.regs gi = some r' →
        r.writes = r'.writes := by
  intro f k gi hf hd r r' hr hr'
  obtain ⟨fa, ra0, ea⟩ := a
  simp only at hf
  subst hf
  have hW' : instrDM s ra0 gi = true := by
    simp only [stepDM, Bool.and_eq_true] at hW
    obtain ⟨-, hW⟩ := hW
    simpa [hd] using hW
  cases hn : notGSt gi
  · exact stv_writes (instrDM_gst hW' hn) h.2.2 hr hr'
  · rw [iexC_writes hn hr, iexC_writes hn hr']

/-- A checked drain for `T0` tiles gives the drain for `T0 + 3m` under the relation, with the same writes. -/
theorem drain_of_walkW {s : List (Nat × SymTerm × SymTerm)} {T0 : Nat} (h9 : 9 ≤ T0) (h4 : T0 + 3 * m ≤ 1000)
    (hM : Mroom M) (hm : m ≤ Mmax) :
    ∀ {n : Nat} {a e b : CSt}, walkDM s T0 n a e = true → CRel (TripRel m) a b →
      ∃ ws, cstepNW Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) n a = some (e, ws) ∧
        ∃ e', cstepNW Sol.Tc.Gemm.body (iexC (TLy M (stwExt m s))) (decS (T0 + 3 * m)) n b = some (e', ws) ∧
          CRel (TripRel m) e e'
  | 0, a, e, b, hw, h => by
    simp only [walkDM] at hw
    rw [← cstEq_eq hw]
    exact ⟨[], rfl, b, rfl, h⟩
  | n + 1, a, e, b, hw, h => by
    simp only [walkDM, Bool.and_eq_true] at hw
    obtain ⟨h0, hw⟩ := hw
    split at hw
    · rename_i a' ra hst
      have hst' := ctstep_mono (fun pr gi r h => iexL_le M s h) hst
      have hI : IexSimW3 (TripRel m) (iexC (TLy M s)) (iexC (TLy M (stwExt m s))) Sol.Tc.Gemm.body
          (fun c => stepDM s T0 c = true) := by
        intro f k a b gi r hWc hf hR ha
        simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
        exact instrDM_sound hWc hM hm (by omega) hR ha
      have hD : DecSimW2 (TripRel m) (decS T0) (decS (T0 + 3 * m)) Sol.Tc.Gemm.body
          (fun c => stepDM s T0 c = true) := by
        intro f k a b g s₁ s₂ hWc hf hR
        simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
        exact guardDM_sound hWc hR h9 h4
      obtain ⟨b', rb, hbst, hr'⟩ := ctstep_simW3 hI hD h0 h hst'
      have hwr := step_writes h hst' hbst (drain_writesP h0 h)
      obtain ⟨ws, hl, e', hrr, hre⟩ := drain_of_walkW h9 h4 hM hm hw hr'
      refine ⟨ra.writes ++ ws, ?_, e', ?_, hre⟩
      · simp [cstepNW, hst', hl]
      · simp [cstepNW, hbst, hrr, hwr]
    · cases hw

end Sol.TcAnyM
