import Sol.TcAnyM.AccStepM

/-! # The epilogue's packs

`d ← {lo, hi}` with `lo` and `hi` chain registers: the packed register holds the pair of chains, and
three trips on the pair of chains extended. The pack branch of the relation holds. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem mk2_pack_app {q : PackTy} {x y : SymTerm} (hx : IsAcc x = true) :
    mk2 (.pack q) x y = .app2 (.pack q) x y := by
  obtain ⟨f, p, r, rfl⟩ : ∃ f p r, x = .app2 f p r := by
    cases x <;> simp [IsAcc] at hx; exact ⟨_, _, _, rfl⟩
  cases f <;> simp only [IsAcc, reduceCtorEq] at hx
  unfold mk2
  split <;> simp_all [isUnknownTerm]

theorem isData_of_acc {x : SymTerm} (hx : IsAcc x = true) : isDataNonIntTerm x = true := by
  obtain ⟨f, p, r, rfl⟩ : ∃ f p r, x = .app2 f p r := by
    cases x <;> simp [IsAcc] at hx; exact ⟨_, _, _, rfl⟩
  cases f <;> simp_all [IsAcc, isDataNonIntTerm]

/-- The chain in register `i` and its partner, from the relation. -/
theorem chain_get {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : accKeyB (tyCode τ, i) = true) :
    IsAcc (a.get τ i) = true ∧ accExtB (mirB i) m (a.get τ i) = some (b.get τ i) := by
  have hr := h.2.2 τ i
  obtain ⟨n1, n2, n3, n4, n5⟩ := accKey_other hk
  unfold KeyRel at hr
  simpa only [n1, n2, n3, n4, n5, hk, if_false, if_true, Bool.false_eq_true] using hr

theorem pack_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {p : PackTy} {d : Reg (.bits p.whole)} {rl rh : Reg (.bits p.part)}
    (hkd : packKeyB (tyCode (.bits p.whole), d.idx) = true)
    (hkl : accKeyB (tyCode (.bits p.part), rl.idx) = true) (hkh : accKeyB (tyCode (.bits p.part), rh.idx) = true)
    (hml : mirB rl.idx = (d.idx % 2 == 1)) (hmh : mirB rh.idx = false)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.pack p d (.reg rl) (.reg rh)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.pack p d (.reg rl) (.reg rh)) D = some (b', rs) ∧ TripRel m a' b' := by
  obtain ⟨al, el⟩ := chain_get h hkl
  obtain ⟨ah, eh⟩ := chain_get h hkh
  rw [hmh] at eh
  have bl := isAcc_extB al el
  have bh := isAcc_extB ah eh
  simp only [pureStepInstr, PureRegs.opnd, isData_of_acc al, isData_of_acc ah, isData_of_acc bl,
    isData_of_acc bh, Bool.and_self, if_true, pureMk2_eq, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, tripRel_setRel h ?_⟩
  rw [mk2_pack_app al, mk2_pack_app bl]
  have n : addrKey (tyCode (.bits p.whole), d.idx) = false ∧ ktKey (tyCode (.bits p.whole), d.idx) = false ∧
      (tyCode (.bits p.whole), d.idx) ≠ (3, 668) ∧ (tyCode (.bits p.whole), d.idx) ≠ (3, 631) ∧
      (tyCode (.bits p.whole), d.idx) ≠ (4, 60) ∧ accKeyB (tyCode (.bits p.whole), d.idx) = false := by
    simp only [packKeyB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkd
    obtain ⟨⟨e1, e2⟩, e3⟩ := hkd
    refine ⟨by simp [addrKey, e1]; omega, by simp [ktKey, e1], by simp [e1], by simp [e1], ?_, by simp [accKeyB, e1]⟩
    simp [e1]; omega
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
  unfold KeyRel
  simp only [n1, n2, n3, n4, n5, n6, hkd, if_false, if_true, Bool.false_eq_true]
  have eh' : accExt m (a.get (.bits p.part) rh.idx) = some (b.get (.bits p.part) rh.idx) := eh
  simp only [valExt, al, ah, Bool.and_self, if_true, ← hml, el, eh']

/-- Check: a pack of two chain registers into a pack register. -/
def packOKM (_a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .pack p d (.reg rl) (.reg rh) =>
      packKeyB (tyCode (.bits p.whole), d.idx) && accKeyB (tyCode (.bits p.part), rl.idx) &&
      accKeyB (tyCode (.bits p.part), rh.idx) && (mirB rl.idx == (d.idx % 2 == 1)) && !mirB rh.idx
  | _ => false

theorem packOKM_sound {a : PureRegs} {gi : GInstr} (hok : packOKM a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [packOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i p d rl rh hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hd, hl⟩, hh⟩, hml⟩, hmh⟩ := hok
    have hk : LocKind gi.instr := by rw [hi]; trivial
    apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
    intro a' rs has
    rw [hi] at has ⊢
    obtain ⟨b', hb', hr⟩ := pack_stepInstr h hd hl hh hml hmh has
    exact ⟨b', rs, hb', hr⟩
  · cases hok

/-! ## Global stores and the return -/

/-- A plain operand list read on the trip three on: renamed. -/
theorem agree_rnR {a b : PureRegs} (h : TripRel m a b) {S : List (Ty × Nat)}
    (hs : ∀ p ∈ S, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false) :
    AgreeOn S (rnR (ρL (768 * m)) a) b := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  intro p hp
  obtain ⟨hk, hacc⟩ := hs p hp
  rw [get_rn hL.initReg, get_rn_of_plain h hk hacc]

theorem iex_stv {gi : GInstr} {t : ITy} {w : Width} {x : Address (.bits .w64)} {vs : List (Operand (.bits w))}
    (hg : gi.guard = none) (hi : gi.instr = .stv .global t w x vs) (pr : PureRegs) :
    (iexX M pr gi).map (fun r => (r.regs, r.mayExit)) =
      if w == t.width && (vs.length == 1 || vs.length == 2 || vs.length == 4) &&
          isTotalInt (paramSpecIntVar Sol.TcKS.GemmRun.ps) (pr.addr x) then
        some (Sol.mapRegs rmG pr, false) else none := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg hi; subst hg hi
  unfold iexX Sol.Tc.SymTc.pathExecT
  simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Sol.Tc.SymTc.isTcI,
    Bool.false_eq_true, if_false, pureExecStmtD, shCase, gInstrGuardTermPure, isTotalPred, Bool.and_true,
    Option.isNone_none, Bool.and_false, ite_false]
  split_ifs <;> simp

theorem stv_sim {gi : GInstr} {t : ITy} {w : Width} {x : Address (.bits .w64)} {vs : List (Operand (.bits w))}
    (hg : gi.guard = none) (hi : gi.instr = .stv .global t w x vs) {a b : PureRegs} (h : TripRel m a b)
    (hbase : rn (ρL (768 * m)) a.base = a.base)
    (hs : ∀ p ∈ x.regs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hdV : ∀ v, paramSpecIntVar Sol.TcKS.GemmRun.ps (ρL (768 * m) v) = paramSpecIntVar Sol.TcKS.GemmRun.ps v :=
    hL.cls (by intros; rfl)
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase, h.1]
  have hx : b.addr x = rn (ρL (768 * m)) (a.addr x) := by
    rw [← addr_agree hbs x (agree_rnR h hs), addr_rn hL.inj hL.initReg]
  have ea := iex_stv (M := M) hg hi a
  have eb := iex_stv (M := M) hg hi b
  rw [ha] at ea
  rw [hx, isTotalInt_rn hdV] at eb
  split_ifs at ea eb with hc
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ea
    cases hr : iexX M b gi with
    | none => rw [hr] at eb; cases eb
    | some r' =>
      rw [hr] at eb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eb
      refine ⟨r', rfl, ?_, by rw [ea.2, eb.2]⟩
      rw [ea.1, eb.1]
      exact tripRel_mapRegs h
  · cases ea

/-- Check: an unguarded global vector store, its address from plain registers; its address and values
fixed by the renaming (so both sides store the same terms). -/
def stvOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && symTermEq (rn (ρL 768) a.base) a.base && match gi.instr with
  | .stv .global _ _ x vs => srcsPlainBM a x.regs &&
      (symTermEq (rn (ρL 768) (a.addr x)) (a.addr x) &&
        vs.all (fun v => srcsPlainBM a v.regs && symTermEq (rn (ρL 768) (a.opnd v)) (a.opnd v)))
  | _ => false

theorem stvOKM_sound {a : PureRegs} {gi : GInstr} (hok : stvOKM a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [stvOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨hg, hb⟩, hok⟩ := hok
  split at hok
  · rename_i t w x vs hi
    simp only [Bool.and_eq_true] at hok
    exact stv_sim hg hi h (Sol.TcAnyM.rn_fix_any hb _) (srcsPlainM_of hok.1) ha
  · cases hok

/-- Check: the return. -/
def retOKM (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ret => true
  | _ => false

theorem retOKM_sound {a : PureRegs} {gi : GInstr} (hok : retOKM gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [retOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i hi
    obtain ⟨g, i, site, order, strong, sc⟩ := gi
    simp only at hg hi; subst hg hi
    unfold iexX Sol.Tc.SymTc.pathExecT at ha ⊢
    simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Sol.Tc.SymTc.isTcI,
      Bool.false_eq_true, if_false, pureExecStmtD, shCase, Option.map_some, Option.some.injEq,
      Option.isNone_none, Bool.and_false, ite_false] at ha ⊢
    subst ha
    exact ⟨_, rfl, tripRel_mapRegs h, rfl⟩
  · cases hok

/-! ## Shared loads and stores, for any tables -/

/-- The executor with tables `T`. -/
def iexC (T : TcCfg) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL T Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps rmG (decS 16) pr (.instr gi)

theorem iexX_eq (M : Nat) : iexX M = iexC (TLx M) := rfl

/-- Setting registers to fixed variables keeps the relation, if they are plain. -/
theorem tripRel_setVars {a b : PureRegs} (h : TripRel m a b) (f : Nat → Var) (hf : ∀ j, ρL (768 * m) (f j) = f j) :
    ∀ (ds : List (Reg B32)) (k : Nat), (∀ d ∈ ds, PlainKeyM (tyCode B32, d.idx)) →
      TripRel m ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (f j))) a)
        ((ds.zipIdx k).foldl (fun p (d, j) => p.set B32 d.idx (.var (f j))) b)
  | [], _, _ => h
  | d :: ds, k, hd => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    have h1 : TripRel m (a.set B32 d.idx (.var (f k))) (b.set B32 d.idx (.var (f k))) := by
      apply tripRel_setRel h
      have := keyRel_plain (m := m) (hd d (by simp)) (.var (f k))
      simpa [rn, hf] using this
    exact tripRel_setVars h1 f hf ds (k + 1) (fun d' hd' => hd d' (by simp [hd']))

theorem ldv_sim {T : TcCfg} {gi : GInstr} {t : ITy} {ds : List (Reg B32)} {x : Address B32}
    (hg : gi.guard = none) (hi : gi.instr = .ldv .shared t .w32 ds x) {a b : PureRegs} (h : TripRel m a b)
    (hbase : rn (ρL (768 * m)) a.base = a.base)
    (hs : ∀ p ∈ x.regs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hd : ∀ d ∈ ds, PlainKeyM (tyCode B32, d.idx))
    (hA : rn (ρL (768 * m)) (a.addr x) = a.addr x)
    {r : PureExecResult} (ha : iexC T a gi = some r) :
    ∃ r', iexC T b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase, h.1]
  have hx : b.addr x = a.addr x := by
    rw [← addr_agree hbs x (agree_rnR h hs), addr_rn hL.inj hL.initReg, hA]
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg hi; subst hg hi
  unfold iexC Sol.Tc.SymTc.pathExecT at ha ⊢
  simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Option.isNone_none,
    Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and, ite_true, shvCase, hx] at ha ⊢
  cases hl : T.ldv.lookup site with
  | none => rw [hl] at ha; cases ha
  | some A =>
    rw [hl] at ha
    simp only [Option.bind_eq_bind, Option.bind_some] at ha ⊢
    split_ifs at ha ⊢ with hc
    simp only [Option.some.injEq] at ha
    subst ha
    refine ⟨_, rfl, ?_, rfl⟩
    exact tripRel_setVars h _ (fun j => by simp [ldvVar, ρL, movedW]) ds 0 hd

/-- Check: a shared vector load into plain registers at an address the renaming fixes. -/
def ldvOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && symTermEq (rn (ρL 768) a.base) a.base && match gi.instr with
  | .ldv .shared _ .w32 ds x => srcsPlainBM a x.regs && ds.all (fun d => plainKeyBM (tyCode B32, d.idx)) &&
      symTermEq (rn (ρL 768) (a.addr x)) (a.addr x)
  | _ => false

theorem ldvOKM_sound {T : TcCfg} {a : PureRegs} {gi : GInstr} (hok : ldvOKM a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexC T a gi = some r) :
    ∃ r', iexC T b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [ldvOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨hg, hb⟩, hok⟩ := hok
  split at hok
  · rename_i t ds x hi
    simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨⟨hs, hd⟩, hA⟩ := hok
    exact ldv_sim hg hi h (Sol.TcAnyM.rn_fix_any hb _) (srcsPlainM_of hs) (fun d hd' => plainKeyM_of (hd d hd'))
      (Sol.TcAnyM.rn_fix_any hA _) ha
  · cases hok

/-- The epilogue's checks so far. -/
def epiOKM (a : PureRegs) (gi : GInstr) : Bool :=
  ord2OKM a gi || packOKM a gi || stvOKM a gi || retOKM gi

theorem epiOKM_sound {a : PureRegs} {gi : GInstr} (hok : epiOKM a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [epiOKM, Bool.or_eq_true] at hok
  rcases hok with ((hk | hk) | hk) | hk
  · exact ord2OKM_sound hk h ha
  · exact packOKM_sound hk h ha
  · exact stvOKM_sound hk h ha
  · exact retOKM_sound hk h ha

end Sol.TcAnyM
