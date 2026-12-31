import Sol.TcAnyS.Assemble
import Sol.TcAnyM.TcTrip

/-! # Checking the trip's positions

Boolean checks on the concrete left registers and instruction, one per instruction shape, each with a
soundness theorem giving the trace simulation's obligation at that instruction. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
variable {m M : Nat}
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- A plain key, as a Boolean: not shifted, address, K-term or chain. -/
def plainKeyBM (k : RegKey) : Bool := plainKeyB k && !accKeyB k && !packKeyB k

theorem plainKeyM_of {k : RegKey} (h : plainKeyBM k = true) : PlainKeyM k := by
  simp only [plainKeyBM, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨plainKey_of h.1.1, h.1.2, h.2⟩

def srcsPlainBM (a : PureRegs) (l : List (Ty × Nat)) : Bool :=
  l.all fun p => plainKeyBM (tyCode p.1, p.2) && !IsAcc (a.get p.1 p.2)

def dstsPlainBM (l : List (Ty × Nat)) : Bool := l.all fun p => plainKeyBM (tyCode p.1, p.2)

theorem srcsPlainM_of {a : PureRegs} {l : List (Ty × Nat)} (h : srcsPlainBM a l = true) :
    ∀ p ∈ l, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨plainKeyM_of this.1, this.2⟩

theorem dstsPlainM_of {l : List (Ty × Nat)} (h : dstsPlainBM l = true) : ∀ p ∈ l, PlainKeyM (tyCode p.1, p.2) :=
  fun p hp => plainKeyM_of (List.all_eq_true.mp h p hp)

/-- Shape 1: an ordinary instruction on plain registers. -/
def ordOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && locKindB gi.instr && srcsPlainBM a gi.instr.srcs && dstsPlainBM gi.instr.dsts &&
    symTermEq (rn (ρL 768) a.base) a.base

theorem ordOKM_sound {a : PureRegs} {gi : GInstr} (hok : ordOKM a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [ordOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hg, hk⟩, hs⟩, hd⟩, hb⟩ := hok
  apply Sol.TcAnyM.iex_sim_ordinary hg (locKind_of hk) _ ha
  intro a' rs has
  obtain ⟨b', rs', hb', hr, -⟩ := Sol.TcAnyM.plain_stepInstr h (Sol.TcAnyM.rn_fix_any hb _) (locKind_of hk)
    (srcsPlainM_of hs) (dstsPlainM_of hd) has
  exact ⟨b', rs', hb', hr⟩

/-- Shape 1b: a conversion, predicate operation or low multiply-add on plain registers. -/
def ord2OKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && locKind2B gi.instr && srcsPlainBM a gi.instr.srcs && dstsPlainBM gi.instr.dsts &&
    symTermEq (rn (ρL 768) a.base) a.base

theorem ord2OKM_sound {a : PureRegs} {gi : GInstr} (hok : ord2OKM a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [ord2OKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hg, hk⟩, hs⟩, hd⟩, hb⟩ := hok
  apply Sol.TcAnyM.iex_sim_ordinary2 hg (locKind2_of hk) _ ha
  intro a' rs has
  obtain ⟨b', rs', hb', hr, -⟩ := Sol.TcAnyM.plain_stepInstr2 h (Sol.TcAnyM.rn_fix_any hb _) (locKind2_of hk)
    (srcsPlainM_of hs) (dstsPlainM_of hd) has
  exact ⟨b', rs', hb', hr⟩

/-- Shape 2: an accumulate `fbin` of two plain registers, one an accumulator not kept as a chain. -/
def accOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .fbin _ _ t d (.reg rx) (.reg ry) =>
      plainKeyBM (tyCode (.bits t.width), d.idx) && plainKeyBM (tyCode (.bits t.width), rx.idx) &&
      plainKeyBM (tyCode (.bits t.width), ry.idx) && notUnknownB (a.get (.bits t.width) rx.idx) &&
      notUnknownB (a.get (.bits t.width) ry.idx) &&
      (IsAcc (a.get (.bits t.width) rx.idx) || IsAcc (a.get (.bits t.width) ry.idx))
  | _ => false

theorem accOKM_sound {a : PureRegs} {gi : GInstr} (hok : accOKM a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [accOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i op mods t d rx ry hi
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨hd, hx⟩, hy⟩, hux⟩, huy⟩, hacc⟩ := hok
    have hk : LocKind gi.instr := by rw [hi]; trivial
    apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
    intro a' rs has
    rw [hi] at has ⊢
    have hux' : a.get (.bits t.width) rx.idx ≠ .unknown := by intro e; rw [e] at hux; cases hux
    have huy' : a.get (.bits t.width) ry.idx ≠ .unknown := by intro e; rw [e] at huy; cases huy
    obtain ⟨b', hb', hr⟩ := Sol.TcAnyM.acc_stepInstr h (plainKeyM_of hd) (plainKeyM_of hx) (plainKeyM_of hy)
      hux' huy' hacc has
    exact ⟨b', rs, hb', hr⟩
  · cases hok

theorem keyRel_const {k : RegKey} {δ : Int} (hk : deltaOf k = some δ) {x y : SymTerm} :
    KeyRel m k x y ↔ ∃ z, x = .const z ∧ y = .const (z + δ * m) := by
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

/-- The most three-trip shifts the checks allow. -/
def Mmax : Nat := 331

/-- Shape 3 for any `m ≤ Mmax`: a counter step whose sum stays below the wrap for `Mmax` shifts. -/
def incOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ibin .add t d (.reg r) (.imm c) =>
      d.idx == r.idx && match deltaOf (tyCode (.bits t.width), r.idx), a.get (.bits t.width) r.idx with
      | some δ, .const z => decide (0 ≤ δ) &&
          decide ((t.read z + t.read (c % 2 ^ t.width.bits)) % 2 ^ t.width.bits + δ * Mmax < 2 ^ t.width.bits)
      | _, _ => false
  | _ => false

theorem incOKM_sound {a : PureRegs} {gi : GInstr} (hok : incOKM a gi = true) (hm : m ≤ Mmax) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [incOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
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
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ * m) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      have hkd : ∀ z', KeyRel m (tyCode (.bits t.width), d.idx) (.const z') (.const (z' + δ * m)) := by
        intro z'; rw [hdr]; exact (keyRel_const hδk).mpr ⟨z', rfl, rfl⟩
      have hmm : δ * (m : Int) ≤ δ * (Mmax : Int) := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hδ
      obtain ⟨b', hb', hr⟩ := Sol.TcAnyM.inc_stepInstr h hz hzb hkd (mul_nonneg hδ (by positivity))
        (by omega) has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

theorem constOp_sound {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {y : Operand τ} {k : Int}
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
      have hr := h.2.2 τ ry.idx
      obtain ⟨h1, h2, h3, h4, h5⟩ := plainKey_of hp
      cases hc : accKeyB (tyCode τ, ry.idx)
      · cases hc2 : packKeyB (tyCode τ, ry.idx)
        · have hpm : PlainKeyM (tyCode τ, ry.idx) := ⟨plainKey_of hp, hc, hc2⟩
          simp only [Sol.TcAnyM.opnd_reg, Sol.TcAnyM.get_rn_of_plain h hpm hn, hk, rn_const]
        · unfold KeyRel at hr
          simp only [h1, h2, h3, h4, h5, hc, hc2, if_false, if_true, Bool.false_eq_true, hk, valExt,
            Option.some.injEq] at hr
          simp only [Sol.TcAnyM.opnd_reg, ← hr]
      · unfold KeyRel at hr
        simp only [h1, h2, h3, h4, h5, hc, if_false, if_true, Bool.false_eq_true, hn] at hr
        exact absurd hr.1 (by simp)
    · cases hy
  | shared off => simp [constOpB] at hy

/-- Shape 4 for any `m ≤ Mmax`: a test of a counter against a constant, deciding alike for every
shift up to `Mmax`. -/
def setpOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp cmp t d (.reg r) y =>
      plainKeyBM (tyCode .pred, d.idx) &&
      match deltaOf (tyCode (.bits t.width), r.idx), a.get (.bits t.width) r.idx, constOpB a y with
      | some δ, .const z, some k => (List.range (Mmax + 1)).all fun j =>
          Fn2.eval (.setp cmp t) z k == Fn2.eval (.setp cmp t) (z + δ * j) k
      | _, _, _ => false
  | _ => false

theorem setpOKM_sound {a : PureRegs} {gi : GInstr} (hok : setpOKM a gi = true) (hm : m ≤ Mmax) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [setpOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d rr y hi
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hd, hok⟩ := hok
    split at hok
    · rename_i δ z k hδk hz hy
      have hc := beq_iff_eq.mp (List.all_eq_true.mp hok m (List.mem_range.mpr (by omega)))
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ * m) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      obtain ⟨hya, hyb⟩ := constOp_sound h hy
      obtain ⟨b', hb', hr⟩ := Sol.TcAnyM.setp_stepInstr h hz hzb hya hyb (plainKeyM_of hd) hc has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

/-- Shape 5 for any `m ≤ Mmax`: the widened product, fitting for `Mmax` shifts. -/
def mulWOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .mulWide t d (.reg r) (.imm c) =>
      t.width != .w64 &&
      match deltaOf (tyCode (.bits t.width), r.idx), deltaOf (tyCode (.bits t.width.dbl), d.idx),
        a.get (.bits t.width) r.idx with
      | some δ, some δ', .const z => δ' == δ * (c % 2 ^ t.width.bits) && decide (0 ≤ z) && decide (0 ≤ δ) &&
          decide (z + δ * Mmax < 2 ^ (t.width.bits - 1)) && t.read (c % 2 ^ t.width.bits) == c % 2 ^ t.width.bits &&
          decide (0 ≤ c % 2 ^ t.width.bits) &&
          decide ((z + δ * Mmax) * (c % 2 ^ t.width.bits) < 2 ^ t.width.dbl.bits)
      | _, _, _ => false
  | _ => false

theorem read_small {t : ITy} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ (t.width.bits - 1)) : t.read x = x := by
  unfold ITy.read toSigned
  have hb : 1 ≤ t.width.bits := by cases t.width <;> decide
  have : (2 : Int) ^ (t.width.bits - 1) ≤ 2 ^ t.width.bits := pow_le_pow_right₀ (by norm_num) (by omega)
  split_ifs <;> omega

theorem mulWOKM_sound {a : PureRegs} {gi : GInstr} (hok : mulWOKM a gi = true) (hm : m ≤ Mmax) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [mulWOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rr c hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨hw, hok⟩ := hok
    split at hok
    · rename_i δ δ' z hδk hδk' hz
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨hδ', hz0⟩, hδ⟩, hbd⟩, hr3⟩, hc0⟩, hfit⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) rr.idx = .const (z + δ * m) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) rr.idx)
        rw [hz] at e1; cases e1; exact e2
      have hmm : δ * (m : Int) ≤ δ * (Mmax : Int) := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hδ
      have hδm : 0 ≤ δ * (m : Int) := mul_nonneg hδ (by positivity)
      have hkd : ∀ z', KeyRel m (tyCode (.bits t.width.dbl), d.idx) (.const z')
          (.const (z' + δ * m * (c % 2 ^ t.width.bits))) := by
        intro z'
        rw [show δ * m * (c % 2 ^ t.width.bits) = δ' * m by rw [hδ']; ring]
        exact (keyRel_const hδk').mpr ⟨z', rfl, rfl⟩
      have hp1 : (2 : Int) ^ (t.width.bits - 1) ≤ 2 ^ t.width.bits := pow_le_pow_right₀ (by norm_num) (by omega)
      have hfit' : (z + δ * m) * (c % 2 ^ t.width.bits) < 2 ^ t.width.dbl.bits :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) hc0) hfit
      obtain ⟨b', hb', hr⟩ := Sol.TcAnyM.mulWide_stepInstr h hz hzb hw (read_small hz0 (by omega))
        (read_small (by omega) (by omega)) hr3 hz0 (by omega) hδm hc0 hfit' hkd has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

theorem pev_app2_none_left {C : Sol.Tc.Poly.Ctx} {f : Fn2} {a b : SymTerm} (h : Sol.Tc.Poly.pev C a = none) :
    Sol.Tc.Poly.pev C (.app2 f a b) = none := by
  simp only [Sol.Tc.Poly.pev, h, Option.bind_eq_bind, Option.bind_none]

/-- A sum of a base with no polynomial form and a constant: the register rewrite leaves it, for every
constant and every renaming of the base. -/
theorem uniP_add_fix {X : SymTerm} (h0 : Sol.Tc.Poly.pev C0 X = none) (h1 : Sol.Tc.Poly.pev (CT 0) X = none)
    (d : Nat) (t : ITy) (c : Int) :
    uniP (.app2 (.ibin .add t) (rn (ρL d) X) (.const c)) = .app2 (.ibin .add t) (rn (ρL d) X) (.const c) := by
  apply uniP_of_pev_none
  · apply pev_app2_none_left; rw [pev_rn (vmap0_ρL d)]; exact h0
  · apply pev_app2_none_left; rw [pev_rn (vmapT_ρL d 0)]; exact h1

/-- Shape 6 for any `m`: an address sum of a plain base with no polynomial form and the global offset. -/
def addrOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ibin .add t d (.reg rb) (.reg ro) =>
      addrKey (tyCode (.bits t.width), d.idx) && plainKeyBM (tyCode (.bits t.width), rb.idx) &&
      !IsAcc (a.get (.bits t.width) rb.idx) && notConstB (a.get (.bits t.width) rb.idx) &&
      notUnknownB (a.get (.bits t.width) rb.idx) &&
      (Sol.Tc.Poly.pev C0 (a.get (.bits t.width) rb.idx)).isNone &&
      (Sol.Tc.Poly.pev (CT 0) (a.get (.bits t.width) rb.idx)).isNone &&
      match deltaOf (tyCode (.bits t.width), ro.idx), a.get (.bits t.width) ro.idx with
      | some δ, .const z => δ == 384 && decide (0 < z)
      | _, _ => false
  | _ => false

theorem addrOKM_sound {a : PureRegs} {gi : GInstr} (hok : addrOKM a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hdV : ∀ v, paramSpecIntVar Sol.TcKS.GemmRun.ps (ρL (768 * m) v) = paramSpecIntVar Sol.TcKS.GemmRun.ps v :=
    hL.cls (by intros; rfl)
  simp only [addrOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rb ro hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hb⟩, hacc⟩, hc⟩, hu⟩, hp0⟩, hp1⟩, hok⟩ := hok
    split at hok
    · rename_i δ z hδk hz
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨rfl, hz0⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) ro.idx = .const (z + 384 * m) := by
        obtain ⟨z', e1, e2⟩ := (keyRel_const hδk).mp (h.2.2 (.bits t.width) ro.idx)
        rw [hz] at e1; cases e1; exact e2
      have hXc : ∀ c, a.get (.bits t.width) rb.idx ≠ .const c := by
        intro c e; rw [e] at hc; cases hc
      have hXu : a.get (.bits t.width) rb.idx ≠ .unknown := by intro e; rw [e] at hu; cases hu
      have hua := uniP_add_fix hp0 hp1 0 t z
      rw [ρL_zero, rn_id] at hua
      have hub := uniP_add_fix hp0 hp1 (768 * m) t (z + 384 * m)
      obtain ⟨b', hb', hr⟩ := Sol.TcAnyM.addr_stepInstr h hdV (plainKeyM_of hb) hacc hz hzb hd hXc hXu hz0 hua hub has
      exact ⟨b', rs, hb', hr⟩
    · cases hok
  · cases hok

theorem occOf_shift {a b : PureRegs} (h : TripRel m a b) {site n₀ : Nat}
    (hK : ∀ k, TL.K site = some k → deltaOf (tyCode B32, k) = some 3)
    (h0 : occOf TL.K a site = some n₀) (h1 : 1 ≤ n₀) : occOf TL.K b site = some (n₀ + 3 * m) := by
  unfold occOf at h0 ⊢
  cases hk : TL.K site with
  | none => rw [hk] at h0; simp at h0; omega
  | some k =>
    rw [hk] at h0
    simp only at h0 ⊢
    split at h0
    · rename_i z hz
      split_ifs at h0 with hz0
      simp only [Option.some.injEq] at h0
      obtain ⟨z', e1, e2⟩ := (keyRel_const (hK k hk)).mp (h.2.2 B32 k)
      rw [hz] at e1; cases e1
      rw [e2]
      simp only
      rw [if_pos (by omega)]
      congr 1; omega
    · cases h0

theorem TLx_K {M : Nat} : (TLx M).K = TL.K := by unfold TLx; rfl

/-- Room in the extended tables for every allowed shift. -/
def Mroom (M : Nat) : Prop := 16 + 3 * Mmax ≤ M

theorem ldm_perM {M s n : Nat} {A : SymTerm} (hM : Mroom M) (hm : m ≤ Mmax) (h1 : 1 ≤ n) (h2 : n < 16)
    (hA : (TLx M).ldm.lookup (s, n) = some A) :
    (TLx M).ldm.lookup (s, n + 3 * m) = some (rn (ρL (256 * (3 * m))) A) := by
  rw [show 256 * (3 * m) = 768 * m by ring]
  exact ldmX_perN m h1 (by unfold Mroom at hM; omega) hA

theorem mma_perM {M s n : Nat} {As Bs Cs : List SymTerm} (hM : Mroom M) (hm : m ≤ Mmax) (h1 : 1 ≤ n)
    (h2 : n < 16) (hA : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) :
    (TLx M).mma.lookup (s, n + 3 * m) = some (As.map (rn (ρL (256 * (3 * m)))), Bs.map (rn (ρL (256 * (3 * m)))),
      Cs.map (rn (ρL (256 * (3 * m))))) := by
  rw [show 256 * (3 * m) = 768 * m by ring]
  exact mmaX_perN m h1 (by unfold Mroom at hM; omega) hA

/-- Shape 7 for any `m ≤ Mmax`: `ldmatrix` or `mma.sync` at a loop site, operands plain, occurrence 1 to 15. -/
def tcResOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && isTcI gi.instr && (match gi.instr with | .cpAsync .. => false | _ => true) &&
  decide (399 ≤ gi.site) && srcsPlainBM a gi.instr.srcs && dstsPlainBM gi.instr.dsts &&
  symTermEq (rn (ρL 768) a.base) a.base &&
  (match TL.K gi.site with | some k => deltaOf (tyCode B32, k) == some 3 | none => true) &&
  match occOf TL.K a gi.site with
  | some n => decide (1 ≤ n) && decide (n < 16)
  | none => false

theorem tcResOKM_sound {a : PureRegs} {gi : GInstr} (hok : tcResOKM a gi = true) (hM : Mroom M) (hm : m ≤ Mmax)
    {b : PureRegs} (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [tcResOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, symTermEq_eq_beq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, htc⟩, hnc⟩, hs⟩, hsrc⟩, hdst⟩, hb⟩, hK⟩, hocc⟩ := hok
  have hnc' : ∀ dA sA x o, gi.instr ≠ .cpAsync dA sA x o := by
    intro dA sA x o e; rw [e] at hnc; cases hnc
  have hK' : ∀ k, TL.K gi.site = some k → deltaOf (tyCode B32, k) = some 3 := by
    intro k hk; rw [hk] at hK; simpa using hK
  split at hocc
  · rename_i n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hocc
    obtain ⟨h1, h2⟩ := hocc
    have hn0 : occOf (TLx M).K a gi.site = some n := by rw [TLx_K]; exact hn
    have hn3 : occOf (TLx M).K b gi.site = some (n + 3 * m) := by rw [TLx_K]; exact occOf_shift h hK' hn h1
    exact Sol.TcAnyM.iex_sim_tcRes hg htc hnc' hs h (Sol.TcAnyM.rn_fix_any hb _) (srcsPlainM_of hsrc)
      (dstsPlainM_of hdst) n hn0 hn3 (fun A hA => ldm_perM hM hm h1 h2 hA)
      (fun As Bs Cs hA => mma_perM hM hm h1 h2 hA) ha
  · cases hocc

theorem keyRel_addr_inv {k : RegKey} (hk : addrKey k = true) {x y : SymTerm} (h : KeyRel m k x y) :
    ∃ t X c, x = .app2 (.ibin .add t) X (.const c) ∧
      y = .app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m)) := by
  obtain ⟨k1, k2⟩ := k
  simp only [addrKey, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨rfl, h1⟩, h2⟩ := hk
  unfold KeyRel at h
  have n1 : ¬((4, k2) = (3, 668) ∨ (4, k2) = (3, 630)) := by simp
  have n2 : (4, k2) ≠ (3, 631) := by simp
  have n3 : (4, k2) ≠ (4, 60) := by simp; omega
  have n4 : addrKey (4, k2) = true := by simp [addrKey]; omega
  simp only [n1, n2, n3, n4, if_false, if_true] at h
  obtain ⟨t, X, c, hx, hy, -, -⟩ := h
  exact ⟨t, X, c, hx, hy⟩

/-- Every multiple, the zeroth included. -/
theorem cpaX_perAll {M : Nat} (m : Nat) {s n : Nat} {D S : SymTerm} {z : Int} (h1 : 1 ≤ n) (h2 : n + 3 * m < M)
    (h : (TLx M).cpa.lookup (s, n) = some (D, S, z)) (hS0 : (shiftS S).isSome) :
    ∃ S', shiftSN m S = some S' ∧ (TLx M).cpa.lookup (s, n + 3 * m) = some (rn (ρL (768 * m)) D, S', z) := by
  cases m with
  | zero =>
    refine ⟨S, ?_, by simpa [ρL_zero, rn_id] using h⟩
    unfold shiftS at hS0
    split at hS0
    · simp [shiftSN, ρL_zero, rn_id]
    · cases hS0
  | succ m => exact cpaX_perN m h1 h2 h hS0

/-- The recorded copy entry's source has the shape a trip shifts. -/
def cpaShapeB (site n : Nat) : Bool :=
  match TL.cpa.lookup (site, n) with
  | some (_, S, _) => (shiftS S).isSome
  | none => true

/-- Shape 8 for any `m ≤ Mmax`: `cp.async` at an occurrence below 14, shared address plain, source a
copy-address register. -/
def cpaOKM (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .cpAsync dA (.reg rs 0) _ (some o) =>
      srcsPlainBM a dA.regs && symTermEq (rn (ρL 768) a.base) a.base &&
      addrKey (tyCode B64, rs.idx) && (constOpB a o).isSome &&
      (match TL.K gi.site with | some k => deltaOf (tyCode B32, k) == some 3 | none => true) &&
      match occOf TL.K a gi.site with
      | some n => decide (1 ≤ n) && decide (n < 14) && cpaShapeB gi.site n
      | none => false
  | _ => false

theorem cpaOKM_sound {a : PureRegs} {gi : GInstr} (hok : cpaOKM a gi = true) (hM : Mroom M) (hm : m ≤ Mmax)
    {b : PureRegs} (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hdV : ∀ v, paramSpecIntVar Sol.TcKS.GemmRun.ps (ρL (768 * m) v) = paramSpecIntVar Sol.TcKS.GemmRun.ps v :=
    hL.cls (by intros; rfl)
  simp only [cpaOKM, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i dA rs x o hi
    simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, Option.isSome_iff_exists] at hok
    obtain ⟨⟨⟨⟨⟨hsrc, hb⟩, hak⟩, ⟨k, hko⟩⟩, hK⟩, hocc⟩ := hok
    have hb' := Sol.TcAnyM.rn_fix_any hb (768 * m)
    have hK' : ∀ k, TL.K gi.site = some k → deltaOf (tyCode B32, k) = some 3 := by
      intro k hk; rw [hk] at hK; simpa using hK
    have htc : isTcI gi.instr = true := by rw [hi]; rfl
    rw [Sol.TcAnyM.iex_tc hg htc] at ha ⊢
    split at hocc
    · rename_i n hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hocc
      obtain ⟨⟨h1, h2⟩, hsh⟩ := hocc
      have hD : b.addr dA = rn (ρL (768 * m)) (a.addr dA) := by
        rw [← addr_rn hL.inj hL.initReg]
        symm
        apply Sol.TcAnyM.addr_agree
        · simp only [rnR]; rw [hb']; exact h.1
        · intro p hp
          obtain ⟨hk, hn⟩ := srcsPlainM_of hsrc p hp
          rw [get_rn hL.initReg]
          exact (Sol.TcAnyM.get_rn_of_plain h hk hn).symm
      have hS : shiftSN m (a.addr (.reg rs 0)) = some (b.addr (.reg rs 0)) := by
        obtain ⟨t, X, c, hx, hy⟩ := keyRel_addr_inv hak (h.2.2 B64 rs.idx)
        simp only [PureRegs.addr, beq_self_eq_true, if_true]
        rw [hx, hy]; rfl
      obtain ⟨hoa, hob⟩ := constOp_sound h hko
      have ho : b.opnd o = a.opnd o := by rw [hoa, hob]
      have htab : ∀ D S z, (TLx M).cpa.lookup (gi.site, n) = some (D, S, z) →
          ∃ S', shiftSN m S = some S' ∧
            (TLx M).cpa.lookup (gi.site, n + 3 * m) = some (rn (ρL (768 * m)) D, S', z) := by
        intro D S z hA
        have hA0 : TL.cpa.lookup (gi.site, n) = some (D, S, z) := by
          rw [← hA]; exact (lookup_genTab_lo' (by omega)).symm
        unfold cpaShapeB at hsh; rw [hA0] at hsh
        exact cpaX_perAll m h1 (by unfold Mroom at hM; omega) hA hsh
      have hn0 : occOf (TLx M).K a gi.site = some n := by rw [TLx_K]; exact hn
      have hn3 : occOf (TLx M).K b gi.site = some (n + 3 * m) := by rw [TLx_K]; exact occOf_shift h hK' hn h1
      obtain ⟨hra, hxa, r', hr', hrb, hxb⟩ := Sol.TcAnyM.tcCase_cpa_shift (T := TLx M) hdV hg hi n hn0
        hn3 htab hD hS ho ha
      exact ⟨r', hr', by rw [hra, hrb]; exact h, by rw [hxa, hxb]⟩
    · cases hocc
  · cases hok

theorem noRegOK_sound {a : PureRegs} {gi : GInstr} (hok : noRegOK gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  unfold iexX Sol.Tc.SymTc.pathExecT at ha ⊢
  simp only [noRegOK] at hok
  simp only [hok, if_true, Option.some.injEq] at ha ⊢
  subst ha
  exact ⟨_, rfl, h, rfl⟩

theorem barOK_sound {a : PureRegs} {gi : GInstr} (hok : barOK gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only [barOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨rfl, hok⟩ := hok
  split at hok
  · unfold iexX Sol.Tc.SymTc.pathExecT at ha ⊢
    simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, isTcI, Bool.and_false,
      Bool.false_eq_true, if_false, pureExecStmtD, shCase, Option.map_some, Option.some.injEq] at ha ⊢
    subst ha
    exact ⟨_, rfl, Sol.TcAnyM.tripRel_mapRegs h, rfl⟩
  · cases hok

/-- Any of the shapes, sound for every shift up to `Mmax`. -/
def posOKM (a : PureRegs) (gi : GInstr) : Bool :=
  ordOKM a gi || accOKM a gi || incOKM a gi || setpOKM a gi || mulWOKM a gi || addrOKM a gi || tcResOKM a gi ||
    cpaOKM a gi || noRegOK gi || barOK gi

theorem posOKM_sound {a : PureRegs} {gi : GInstr} (hok : posOKM a gi = true) (hM : Mroom M) (hm : m ≤ Mmax)
    {b : PureRegs} (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [posOKM, Bool.or_eq_true] at hok
  rcases hok with ((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk
  · exact ordOKM_sound hk h ha
  · exact accOKM_sound hk h ha
  · exact incOKM_sound hk hm h ha
  · exact setpOKM_sound hk hm h ha
  · exact mulWOKM_sound hk hm h ha
  · exact addrOKM_sound hk h ha
  · exact tcResOKM_sound hk hM hm h ha
  · exact cpaOKM_sound hk hM hm h ha
  · exact noRegOK_sound hk h ha
  · exact barOK_sound hk h ha

end Sol.TcAnyM
