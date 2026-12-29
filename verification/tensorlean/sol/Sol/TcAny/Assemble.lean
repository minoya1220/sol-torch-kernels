import Sol.TcAny.TcTrip

/-! # Checking the trip's positions

Boolean checks on the concrete left registers and instruction, one per instruction shape, each with a
soundness theorem giving the trace simulation's obligation at that instruction. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcK512.GemmRunG

def plainKeyB (k : RegKey) : Bool :=
  !(k == (3, 668) || k == (3, 630)) && k != (3, 631) && k != (4, 60) && !addrKey k

theorem plainKey_of {k : RegKey} (h : plainKeyB k = true) : PlainKey k := by
  simp only [plainKeyB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨by tauto, h3, h4, h5⟩

def locKindB : Instr → Bool
  | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .selp .. | .mov .. | .movSReg .. | .fbin ..
  | .pack .. | .unpack .. => true
  | _ => false

theorem locKind_of {i : Instr} (h : locKindB i = true) : LocKind i := by
  cases i <;> simp_all [locKindB, LocKind]

/-- The relation's view of the register file: every listed register plain and holding no accumulator. -/
def srcsPlainB (a : PureRegs) (l : List (Ty × Nat)) : Bool :=
  l.all fun p => plainKeyB (tyCode p.1, p.2) && !IsAcc (a.get p.1 p.2)

def dstsPlainB (l : List (Ty × Nat)) : Bool := l.all fun p => plainKeyB (tyCode p.1, p.2)

theorem srcsPlain_of {a : PureRegs} {l : List (Ty × Nat)} (h : srcsPlainB a l = true) :
    ∀ p ∈ l, PlainKey (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨plainKey_of this.1, this.2⟩

theorem dstsPlain_of {l : List (Ty × Nat)} (h : dstsPlainB l = true) : ∀ p ∈ l, PlainKey (tyCode p.1, p.2) :=
  fun p hp => plainKey_of (List.all_eq_true.mp h p hp)

/-- Shape 1: an ordinary instruction on plain registers. -/
def ordOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && locKindB gi.instr && srcsPlainB a gi.instr.srcs && dstsPlainB gi.instr.dsts &&
    symTermEq (rn (ρL 768) a.base) a.base

theorem ordOK_sound {a : PureRegs} {gi : GInstr} (hok : ordOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [ordOK, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hg, hk⟩, hs⟩, hd⟩, hb⟩ := hok
  apply iex_sim_ordinary hg (locKind_of hk) _ ha
  intro a' rs has
  obtain ⟨b', rs', hb', hr, -⟩ := plain_stepInstr h hb (locKind_of hk) (srcsPlain_of hs) (dstsPlain_of hd) has
  exact ⟨b', rs', hb', hr⟩

def notUnknownB : SymTerm → Bool
  | .unknown => false
  | _ => true

/-- Shape 2: an accumulate `fbin` of two plain registers, one an accumulator. -/
def accOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .fbin _ _ t d (.reg rx) (.reg ry) =>
      plainKeyB (tyCode (.bits t.width), d.idx) && plainKeyB (tyCode (.bits t.width), rx.idx) &&
      plainKeyB (tyCode (.bits t.width), ry.idx) && notUnknownB (a.get (.bits t.width) rx.idx) &&
      notUnknownB (a.get (.bits t.width) ry.idx) &&
      (IsAcc (a.get (.bits t.width) rx.idx) || IsAcc (a.get (.bits t.width) ry.idx))
  | _ => false

theorem accOK_sound {a : PureRegs} {gi : GInstr} (hok : accOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [accOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i op m t d rx ry hi
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨hd, hx⟩, hy⟩, hux⟩, huy⟩, hacc⟩ := hok
    have hk : LocKind gi.instr := by rw [hi]; trivial
    apply iex_sim_ordinary hg hk _ ha
    intro a' rs has
    rw [hi] at has ⊢
    have hux' : a.get (.bits t.width) rx.idx ≠ .unknown := by intro e; rw [e] at hux; cases hux
    have huy' : a.get (.bits t.width) ry.idx ≠ .unknown := by intro e; rw [e] at huy; cases huy
    obtain ⟨b', hb', hr⟩ := acc_stepInstr h (plainKey_of hd) (plainKey_of hx) (plainKey_of hy) hux' huy' hacc has
    exact ⟨b', rs, hb', hr⟩
  · cases hok

/-- The shift of each constant-valued register. -/
def deltaOf (k : RegKey) : Option Int :=
  if k = (3, 668) ∨ k = (3, 630) then some 3 else if k = (3, 631) then some 192
  else if k = (4, 60) then some 384 else none

theorem keyRel_const {k : RegKey} {δ : Int} (hk : deltaOf k = some δ) {x y : SymTerm} :
    KeyRel k x y ↔ ∃ z, x = .const z ∧ y = .const (z + δ) := by
  unfold deltaOf at hk
  unfold KeyRel
  split_ifs at hk ⊢ <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;> rfl

/-- Shape 3: a counter step `d ← d + c` on a constant-valued register. -/
def incOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ibin .add t d (.reg r) (.imm c) =>
      d.idx == r.idx && match deltaOf (tyCode (.bits t.width), r.idx), a.get (.bits t.width) r.idx with
      | some δ, .const z => decide (0 ≤ δ) &&
          decide ((t.read z + t.read (c % 2 ^ t.width.bits)) % 2 ^ t.width.bits + δ < 2 ^ t.width.bits)
      | _, _ => false
  | _ => false

theorem incOK_sound {a : PureRegs} {gi : GInstr} (hok : incOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [incOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rr c hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hdr, hok⟩ := hok
    split at hok
    · rename_i δ z hδk hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hδ, hw⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      have hkd : ∀ z', KeyRel (tyCode (.bits t.width), d.idx) (.const z') (.const (z' + δ)) := by
        intro z'; rw [hdr]; exact (keyRel_const hδk).mpr ⟨z', rfl, rfl⟩
      obtain ⟨b', hb', hr⟩ := inc_stepInstr h hz hzb hkd hδ hw has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

/-- An operand that is a constant on the left and the same constant on the right. -/
def constOpB (a : PureRegs) {τ : Ty} (y : Operand τ) : Option Int :=
  match y with
  | .imm _ => match a.opnd y with | .const k => some k | _ => none
  | .reg ry => if plainKeyB (tyCode τ, ry.idx) then
      (match a.get τ ry.idx with | .const k => some k | _ => none) else none
  | .shared _ => none

theorem constOp_sound {a b : PureRegs} (h : TripRel a b) {τ : Ty} {y : Operand τ} {k : Int}
    (hy : constOpB a y = some k) : a.opnd y = .const k ∧ b.opnd y = .const k := by
  cases y with
  | imm z =>
    simp only [constOpB] at hy
    split at hy
    · rename_i k' hk; simp only [Option.some.injEq] at hy; subst hy
      refine ⟨hk, ?_⟩
      cases τ <;> simp_all [PureRegs.opnd]
    · cases hy
  | reg ry =>
    simp only [constOpB] at hy
    split_ifs at hy with hp
    split at hy
    · rename_i k' hk; simp only [Option.some.injEq] at hy; subst hy
      have hn : IsAcc (a.get τ ry.idx) = false := by rw [hk]; rfl
      refine ⟨hk, ?_⟩
      simp only [opnd_reg, get_rn_of_plain h (plainKey_of hp) hn, hk, rn_const]
    · cases hy
  | shared off => simp [constOpB] at hy

/-- Shape 4: a test of a constant-valued register against a constant, deciding alike three trips on. -/
def setpOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp cmp t d (.reg r) y =>
      plainKeyB (tyCode .pred, d.idx) &&
      match deltaOf (tyCode (.bits t.width), r.idx), a.get (.bits t.width) r.idx, constOpB a y with
      | some δ, .const z, some k => Fn2.eval (.setp cmp t) z k == Fn2.eval (.setp cmp t) (z + δ) k
      | _, _, _ => false
  | _ => false

theorem setpOK_sound {a : PureRegs} {gi : GInstr} (hok : setpOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [setpOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d rr y hi
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hd, hok⟩ := hok
    split at hok
    · rename_i δ z k hδk hz hy
      have hc := beq_iff_eq.mp hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      obtain ⟨hya, hyb⟩ := constOp_sound h hy
      obtain ⟨b', hb', hr⟩ := setp_stepInstr h hz hzb hya hyb (plainKey_of hd) hc has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

/-- Shape 5: the global offset as a widened product of the column offset. -/
def mulWOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .mulWide t d (.reg r) (.imm c) =>
      t.width != .w64 &&
      match deltaOf (tyCode (.bits t.width), r.idx), deltaOf (tyCode (.bits t.width.dbl), d.idx),
        a.get (.bits t.width) r.idx with
      | some δ, some δ', .const z => δ' == δ * (c % 2 ^ t.width.bits) && decide (0 ≤ z) && decide (0 ≤ δ) &&
          t.read z == z && t.read (z + δ) == z + δ && t.read (c % 2 ^ t.width.bits) == c % 2 ^ t.width.bits &&
          decide (z + δ < 2 ^ t.width.bits) && decide ((z + δ) * (c % 2 ^ t.width.bits) < 2 ^ t.width.dbl.bits)
      | _, _, _ => false
  | _ => false

theorem read_of_unsigned {t : ITy} (h : t.basic ≠ .s) (x : Int) : t.read x = x := by
  simp [ITy.read, h]

theorem mulWOK_sound {a : PureRegs} {gi : GInstr} (hok : mulWOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [mulWOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rr c hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨hw, hok⟩ := hok
    split at hok
    · rename_i δ δ' z hδk hδk' hz
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨hδ', hz0⟩, hδ⟩, hr1⟩, hr2⟩, hr3⟩, hzδ⟩, hfit⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      have hkd : ∀ z', KeyRel (tyCode (.bits t.width.dbl), d.idx) (.const z')
          (.const (z' + δ * (c % 2 ^ t.width.bits))) := by
        intro z'; rw [← hδ']; exact (keyRel_const hδk').mpr ⟨z', rfl, rfl⟩
      have hp : (0 : ℤ) < 2 ^ t.width.bits := by positivity
      obtain ⟨b', hb', hr⟩ := mulWide_stepInstr h hz hzb hw hr1 hr2 hr3 hz0 hzδ hδ
        (Int.emod_nonneg _ (ne_of_gt hp)) hfit hkd has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

def notConstB : SymTerm → Bool
  | .const _ => false
  | _ => true

/-- Shape 6: an address sum of a plain base and the global offset. -/
def addrOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ibin .add t d (.reg rb) (.reg ro) =>
      addrKey (tyCode (.bits t.width), d.idx) && plainKeyB (tyCode (.bits t.width), rb.idx) &&
      !IsAcc (a.get (.bits t.width) rb.idx) && notConstB (a.get (.bits t.width) rb.idx) &&
      notUnknownB (a.get (.bits t.width) rb.idx) &&
      match deltaOf (tyCode (.bits t.width), ro.idx), a.get (.bits t.width) ro.idx with
      | some δ, .const z => δ == 384 && decide (0 < z) &&
          symTermEq (uniP (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const z)))
            (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const z)) &&
          symTermEq (uniP (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const (z + 384))))
            (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const (z + 384)))
      | _, _ => false
  | _ => false

theorem addrOK_sound {a : PureRegs} {gi : GInstr} (hok : addrOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768) (by norm_num)
  have hdV : ∀ v, paramSpecIntVar Sol.TcK512.GemmRun.ps (ρL 768 v) = paramSpecIntVar Sol.TcK512.GemmRun.ps v :=
    hL.cls (by intros; rfl)
  simp only [addrOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rb ro hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨hd, hb⟩, hacc⟩, hc⟩, hu⟩, hok⟩ := hok
    split at hok
    · rename_i δ z hδk hz
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, symTermEq_eq_beq] at hok
      obtain ⟨⟨⟨rfl, hz0⟩, hua⟩, hub0⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) ro.idx = .const (z + 384) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) ro.idx)
        rw [hz] at e1; cases e1; exact e2
      have hXc : ∀ c, a.get (.bits t.width) rb.idx ≠ .const c := by
        intro c e; rw [e] at hc; cases hc
      have hXu : a.get (.bits t.width) rb.idx ≠ .unknown := by intro e; rw [e] at hu; cases hu
      have hub : uniP (.app2 (.ibin .add t) (rn (ρL 768) (a.get (.bits t.width) rb.idx)) (.const (z + 384))) =
          .app2 (.ibin .add t) (rn (ρL 768) (a.get (.bits t.width) rb.idx)) (.const (z + 384)) := by
        have e := uniP_rn 768 (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const (z + 384)))
        simp only [rn_app2, rn_const] at e
        rw [e, hub0]; rfl
      obtain ⟨b', hb', hr⟩ := addr_stepInstr h hdV (plainKey_of hb) hacc hz hzb hd hXc hXu hz0 hua hub has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

end Sol.TcAny
