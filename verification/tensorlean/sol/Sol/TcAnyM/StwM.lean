import Sol.TcAnyM.EpiM

/-! # The result stores into shared memory, for any tile count

The executor checks each `st.shared` of a packed pair against a table of stored values. For `T0 + 3m`
tiles the table is the `T0` table with each value's chains extended `m` times: `stwExt m`. Which way
each half is nested is read off the value itself (`extV`), the same for every `m`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

/-- The chain has the shape (nested as `b` says): what `accExtB b m` needs, for every `m`. -/
def shapeB (b : Bool) (x : SymTerm) : Bool :=
  match x with
  | .app2 f _ _ =>
    if b then accShapeB (chainR f x).1 && symTermEq (chainR f x).2 (.const 0)
    else accShapeB (chainL f x).1 && symTermEq (chainL f x).2 (.const 0)
  | _ => false

theorem shape_of_ext {b : Bool} {x y : SymTerm} (h : accExtB b m x = some y) : shapeB b x = true := by
  match x, b with
  | .app2 f p q, false =>
    obtain ⟨h1, h2, -⟩ := accExt_some h
    simp [shapeB, h1, h2, symTermEq_iff]
  | .app2 f p q, true =>
    obtain ⟨h1, h2, -⟩ := accExtM_some h
    simp [shapeB, h1, h2, symTermEq_iff]
  | .const _, false => simp [accExtB, accExt] at h
  | .const _, true => simp [accExtB, accExtM] at h
  | .var _, false => simp [accExtB, accExt] at h
  | .var _, true => simp [accExtB, accExtM] at h
  | .unknown, false => simp [accExtB, accExt] at h
  | .unknown, true => simp [accExtB, accExtM] at h
  | .app1 _ _, false => simp [accExtB, accExt] at h
  | .app1 _ _, true => simp [accExtB, accExtM] at h
  | .app3 _ _ _ _, false => simp [accExtB, accExt] at h
  | .app3 _ _ _ _, true => simp [accExtB, accExtM] at h

/-- A stored value the pack branch can extend with the first half nested as `b`. -/
def valOKB (b : Bool) (v : SymTerm) : Bool :=
  match v with
  | .app2 (.pack _) X1 _ => shapeB b X1
  | _ => false

theorem valOK_of_ext {b : Bool} {v w : SymTerm} (h : valExt b m v = some w) (hv : ∀ z, v ≠ .const z) :
    valOKB b v = true := by
  unfold valExt at h
  split at h
  · exact absurd rfl (hv _)
  · rename_i q X1 X2
    split_ifs at h
    split at h
    · rename_i Y1 Y2 e1 e2; exact shape_of_ext e1
    · cases h
  · cases h

/-- The value extended `m` times, nesting read off the value. -/
def extV (m : Nat) (v : SymTerm) : SymTerm :=
  match v with
  | .const z => .const z
  | _ => if valOKB false v then (valExt false m v).getD .unknown else (valExt true m v).getD .unknown

/-- Exactly one nesting fits (checked on the recorded values). -/
def exclB (v : SymTerm) : Bool := !(valOKB false v && valOKB true v)

theorem extV_of {b : Bool} {v w : SymTerm} (h : valExt b m v = some w) (hx : exclB v = true) : extV m v = w := by
  by_cases hc : ∃ z, v = .const z
  · obtain ⟨z, rfl⟩ := hc
    simp only [valExt, Option.some.injEq] at h
    subst h; rfl
  · have hv : ∀ z, v ≠ .const z := fun z e => hc ⟨z, e⟩
    have hok := valOK_of_ext h hv
    have e : extV m v = if valOKB false v then (valExt false m v).getD .unknown
        else (valExt true m v).getD .unknown := by
      unfold extV; split
      · rename_i z; exact absurd rfl (hv z)
      · rfl
    rw [e]
    cases b
    · rw [if_pos hok, h]; rfl
    · have : valOKB false v = false := by
        simp only [exclB, Bool.not_eq_true', Bool.and_eq_false_iff] at hx
        rcases hx with hx | hx
        · exact hx
        · rw [hok] at hx; cases hx
      rw [if_neg (by simp [this]), h]; rfl

/-- The table for `m` more multiples. -/
def stwExt (m : Nat) (stw : List (Nat × SymTerm × SymTerm)) : List (Nat × SymTerm × SymTerm) :=
  stw.map fun e => (e.1, e.2.1, extV m e.2.2)

theorem lookup_stwExt {stw : List (Nat × SymTerm × SymTerm)} {s : Nat} {A V : SymTerm}
    (h : stw.lookup s = some (A, V)) : (stwExt m stw).lookup s = some (A, extV m V) := by
  induction stw with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨s', A', V'⟩ := e
    simp only [stwExt, List.map_cons, List.lookup_cons] at h ⊢
    by_cases hs : s = s'
    · subst hs; simp only [beq_self_eq_true] at h ⊢; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · have : (s == s') = false := by simpa using hs
      simp only [this] at h ⊢
      exact ih h

/-- The tables with a store table of one's own. -/
def TLy (M : Nat) (stw : List (Nat × SymTerm × SymTerm)) : TcCfg := { TLx M with stw := stw }

/-- Not a store the store table checks. -/
def notStw (gi : GInstr) : Bool := match gi.instr with
  | .st .shared _ _ _ _ => false
  | _ => true

theorem iexC_TLy {gi : GInstr} (hn : notStw gi = true) (stw : List (Nat × SymTerm × SymTerm)) (pr : PureRegs) :
    iexC (TLy M stw) pr gi = iexX M pr gi := by
  rw [iexX_eq]
  have hsh : shvCase (TLy M stw) (paramSpecIntVar Sol.TcKS.GemmRun.ps) pr gi =
      shvCase (TLx M) (paramSpecIntVar Sol.TcKS.GemmRun.ps) pr gi := by
    obtain ⟨g, i, site, order, strong, sc⟩ := gi
    simp only [notStw] at hn
    unfold shvCase
    split
    · simp only [TLy]
    · simp_all
    · rfl
  have htc : tcCase (TLy M stw) (paramSpecIntVar Sol.TcKS.GemmRun.ps) pr gi =
      tcCase (TLx M) (paramSpecIntVar Sol.TcKS.GemmRun.ps) pr gi := by
    unfold tcCase; simp only [TLy]
  unfold iexC Sol.Tc.SymTc.pathExecT
  rw [hsh, htc]

theorem stw_sim {stw : List (Nat × SymTerm × SymTerm)} {gi : GInstr} {t : ITy} {w : Width}
    {x : Address Space.shared.addrTy} {rv : Reg (.bits w)}
    (hg : gi.guard = none) (hi : gi.instr = .st .shared t w x (.reg rv)) (hw : w ≠ .w32)
    {a b : PureRegs} (h : TripRel m a b) (hbase : rn (ρL (768 * m)) a.base = a.base)
    (hs : ∀ p ∈ x.regs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hA : rn (ρL (768 * m)) (a.addr x) = a.addr x)
    (hkv : packKeyB (tyCode (.bits w), rv.idx) = true)
    (hx : ∀ A V, stw.lookup gi.site = some (A, V) → exclB V = true)
    {r : PureExecResult} (ha : iexC (TLy M stw) a gi = some r) :
    ∃ r', iexC (TLy M (stwExt m stw)) b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase, h.1]
  have hxa : b.addr x = a.addr x := by
    rw [← addr_agree hbs x (agree_rnR h hs), addr_rn hL.inj hL.initReg, hA]
  have hv : valExt (rv.idx % 2 == 1) m (a.get (.bits w) rv.idx) = some (b.get (.bits w) rv.idx) := by
    have hr := h.2.2 (.bits w) rv.idx
    have n : addrKey (tyCode (.bits w), rv.idx) = false ∧ ktKey (tyCode (.bits w), rv.idx) = false ∧
        (tyCode (.bits w), rv.idx) ≠ (3, 668) ∧ (tyCode (.bits w), rv.idx) ≠ (3, 631) ∧
        (tyCode (.bits w), rv.idx) ≠ (4, 60) ∧ accKeyB (tyCode (.bits w), rv.idx) = false := by
      simp only [packKeyB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkv
      obtain ⟨⟨e1, e2⟩, e3⟩ := hkv
      refine ⟨by simp [addrKey, e1]; omega, by simp [ktKey, e1], by simp [e1], by simp [e1], ?_, by simp [accKeyB, e1]⟩
      simp [e1]; omega
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
    unfold KeyRel at hr
    simpa only [n1, n2, n3, n4, n5, n6, hkv, if_false, if_true, Bool.false_eq_true] using hr
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg hi hx; subst hg hi
  have hw' : (w != Width.w32) = true := by simpa using hw
  unfold iexC Sol.Tc.SymTc.pathExecT at ha ⊢
  simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Option.isNone_none,
    Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and, hw', ite_true, shvCase, hxa, TLy,
    PureRegs.opnd] at ha ⊢
  cases hl : stw.lookup site with
  | none => rw [hl] at ha; cases ha
  | some AV =>
    obtain ⟨A, V⟩ := AV
    rw [hl] at ha
    rw [lookup_stwExt hl]
    dsimp only [bind, Option.bind] at ha ⊢
    by_cases hc : (isTotalInt (paramSpecIntVar Sol.TcKS.GemmRun.ps) (a.addr x) && symTermEq (a.addr x) A &&
        symTermEq (a.get (.bits w) rv.idx) V) = true
    swap
    · simp [hc] at ha
    simp only [hc, ite_true, Option.some.injEq] at ha
    subst ha
    simp only [Bool.and_eq_true, symTermEq_iff] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    rw [h3] at hv
    have hV : b.get (.bits w) rv.idx = extV m V := (extV_of hv (hx A V hl)).symm
    have hc' : (isTotalInt (paramSpecIntVar Sol.TcKS.GemmRun.ps) (a.addr x) && symTermEq (a.addr x) A &&
        symTermEq (b.get (.bits w) rv.idx) (extV m V)) = true := by rw [← h2]; simp [h1, hV, symTermEq_iff]
    simp only [hc', ite_true]
    exact ⟨_, rfl, h, rfl⟩

/-- Check: a result store of a pack register, its address fixed, its table value of one nesting. -/
def stwOKM (stw : List (Nat × SymTerm × SymTerm)) (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && symTermEq (rn (ρL 768) a.base) a.base && match gi.instr with
  | .st .shared _ w x (.reg rv) => (w != .w32) && srcsPlainBM a x.regs &&
      symTermEq (rn (ρL 768) (a.addr x)) (a.addr x) && packKeyB (tyCode (.bits w), rv.idx) &&
      match stw.lookup gi.site with
      | some (_, V) => exclB V
      | none => false
  | _ => false

theorem stwOKM_sound {stw : List (Nat × SymTerm × SymTerm)} {a : PureRegs} {gi : GInstr}
    (hok : stwOKM stw a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexC (TLy M stw) a gi = some r) :
    ∃ r', iexC (TLy M (stwExt m stw)) b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [stwOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨hg, hb⟩, hok⟩ := hok
  split at hok
  · rename_i t w x rv hi
    simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨⟨hw, hs⟩, hA⟩, hk⟩, hl⟩ := hok
    refine stw_sim hg hi hw h (Sol.TcAnyM.rn_fix_any hb _) (srcsPlainM_of hs) (Sol.TcAnyM.rn_fix_any hA _) hk ?_ ha
    intro A V hAV
    rw [hAV] at hl
    exact hl
  · cases hok

end Sol.TcAnyM
