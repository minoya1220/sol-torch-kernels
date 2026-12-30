import Sol.TcAnyM.Assemble
import Sol.TcAnyM.DecM

/-! # The K-term registers for any multiple of three trips

Three instructions write the K-term registers: the loop counter's increment, the loop guard's compare
against 0, and the copy-issue test of the trip register against the tile-count term. Each check reads
only the left state; its soundness holds for every `m`. The two K guards decide alike on both sides
while the right side's numbers stay below the tile count. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem keyRel_kt {k : RegKey} (hk : ktKey k = true) {x y : SymTerm} :
    KeyRel m k x y ↔ ktMap m k x = some y ∧ uniP x = x ∧ uniP y = y := by
  simp only [ktKey, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with (rfl | rfl) | rfl <;> simp [KeyRel, addrKey, ktKey]

theorem nestN_succ' (t : ITy) : ∀ k X, nestN t (k + 1) X = nestN t k (.app2 (.ibin .add t) X (.const 1))
  | 0, _ => rfl
  | k + 1, X => by rw [nestN, nestN_succ' t k X]; rfl

theorem nestN_add (t : ITy) (X : SymTerm) : ∀ j k, nestN t (j + k) X = nestN t k (nestN t j X)
  | _, 0 => rfl
  | j, k + 1 => by rw [← Nat.add_assoc, nestN, nestN_add t X j k]; rfl

theorem incs_eq_nestN (X : SymTerm) : ∀ k, incs k X = nestN ⟨.s, .w32⟩ k X
  | 0 => rfl
  | k + 1 => by rw [incs, incs_eq_nestN X k]; rfl

theorem pev_nestN_none {C : Sol.Tc.Poly.Ctx} {t : ITy} {X : SymTerm} (h : Sol.Tc.Poly.pev C X = none) :
    ∀ k, Sol.Tc.Poly.pev C (nestN t k X) = none
  | 0 => h
  | k + 1 => by
    simp only [nestN, Sol.Tc.Poly.pev, pev_nestN_none h k, Option.bind_eq_bind, Option.bind_none]

theorem isTotalInt_nestN {d : Var → Bool} {t : ITy} {X : SymTerm} (h : isTotalInt d X = true) :
    ∀ k, isTotalInt d (nestN t k X) = true
  | 0 => h
  | k + 1 => by
    simp only [nestN, isTotalInt, isTotalInt_nestN h k, Bool.and_true]
    simp [fn2IsTotalInt]

theorem isIntOnly_nestN {d : Var → Bool} {t : ITy} {X : SymTerm} (h : isIntOnly d X = true) :
    ∀ k, isIntOnly d (nestN t k X) = true
  | 0 => h
  | k + 1 => by
    simp only [nestN, isIntOnly, isIntOnly_nestN h k, Bool.and_true]
    simp [fn2IsIntOnly]

theorem nestN_app2 {t g : _} {p q : SymTerm} :
    ∀ k, ∃ g' p' q', nestN t k (.app2 g p q) = .app2 g' p' q'
  | 0 => ⟨g, p, q, rfl⟩
  | k + 1 => ⟨_, _, _, rfl⟩

theorem mk2_add_one (t : ITy) (g : Fn2) (p q : SymTerm) :
    pureMk2 (.ibin .add t) (.app2 g p q) (.const 1) = .app2 (.ibin .add t) (.app2 g p q) (.const 1) := by
  simp [pureMk2, isUnknownTerm]

theorem mk2_setp_app2_const (cmp : Cmp) (t : ITy) (g : Fn2) (p q : SymTerm) (c : Int) :
    pureMk2 (.setp cmp t) (.app2 g p q) (.const c) = .app2 (.setp cmp t) (.app2 g p q) (.const c) := by
  simp [pureMk2, isUnknownTerm]

theorem mk2_setp_const_app2 (cmp : Cmp) (t : ITy) (g : Fn2) (p q : SymTerm) (c : Int) :
    pureMk2 (.setp cmp t) (.const c) (.app2 g p q) = .app2 (.setp cmp t) (.const c) (.app2 g p q) := by
  simp [pureMk2, isUnknownTerm]

end Sol.TcAnyM

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem uniP_nestN {t : ITy} {X : SymTerm} (h0 : Sol.Tc.Poly.pev C0 X = none)
    (h1 : Sol.Tc.Poly.pev (CT 0) X = none) (k : Nat) : uniP (nestN t k X) = nestN t k X :=
  uniP_of_pev_none (pev_nestN_none h0 k) (pev_nestN_none h1 k)

theorem pev_app2_none_l {C : Sol.Tc.Poly.Ctx} {f : Fn2} {a b : SymTerm} (h : Sol.Tc.Poly.pev C a = none) :
    Sol.Tc.Poly.pev C (.app2 f a b) = none := by
  simp only [Sol.Tc.Poly.pev, h, Option.bind_eq_bind, Option.bind_none]

/-- The loop counter's increment. -/
theorem ktInc_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {t : ITy} {d r : Reg (.bits t.width)} {c : ℤ} {X : SymTerm}
    (hkey : (tyCode (.bits t.width), d.idx) = (3, 630)) (hc : c % 2 ^ t.width.bits = 1)
    (hxa : a.get (.bits t.width) r.idx = .app2 (.ibin .add t) X (.const 1))
    (hxb : b.get (.bits t.width) r.idx = nestN t (3 * m) (.app2 (.ibin .add t) X (.const 1)))
    (htot : isTotalInt (paramSpecIntVar ps) (.app2 (.ibin .add t) X (.const 1)) = true)
    (hio : isIntOnly (paramSpecIntVar ps) (.app2 (.ibin .add t) X (.const 1)) = true)
    (h0 : Sol.Tc.Poly.pev C0 X = none) (h1 : Sol.Tc.Poly.pev (CT 0) X = none)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.ibin .add t d (.reg r) (.imm c)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.ibin .add t d (.reg r) (.imm c)) D = some (b', rs) ∧ TripRel m a' b' := by
  obtain ⟨g', p', q', hy⟩ := nestN_app2 (t := t) (g := .ibin .add t) (p := X) (q := .const 1) (3 * m)
  have hio1 : isIntOnly (paramSpecIntVar ps) X = true ∧ fn2IsIntOnly (.ibin .add t) = true := by
    simp only [isIntOnly, Bool.and_eq_true] at hio; exact ⟨hio.1.2, hio.1.1⟩
  have hio' : isIntOnly (paramSpecIntVar ps)
      (.app2 (.ibin .add t) (.app2 (.ibin .add t) X (.const 1)) (.const 1)) = true := by
    simp only [isIntOnly, hio1.1, hio1.2, Bool.and_self]
  have hiob : isIntOnly (paramSpecIntVar ps)
      (.app2 (.ibin .add t) (nestN t (3 * m) (.app2 (.ibin .add t) X (.const 1))) (.const 1)) = true := by
    simp only [isIntOnly, isIntOnly_nestN hio, hio1.2, Bool.and_self]
  have hmka := mk2_add_one t (.ibin .add t) X (.const 1)
  have hmk : pureMk2 (.ibin .add t) (nestN t (3 * m) (.app2 (.ibin .add t) X (.const 1))) (.const 1) =
      .app2 (.ibin .add t) (nestN t (3 * m) (.app2 (.ibin .add t) X (.const 1))) (.const 1) := by
    rw [hy, mk2_add_one]
  have htb := isTotalInt_nestN (t := t) htot (3 * m)
  simp only [pureStepInstr, PureRegs.opnd, hxa, hc, hmka, htot, hio', isTotalInt, Bool.and_self, Bool.true_and,
    if_true, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [pureStepInstr, PureRegs.opnd, hxb, hc, hmk, htb, hiob, isTotalInt, Bool.and_self, Bool.true_and,
    if_true, Option.some.injEq, Prod.mk.injEq]
  refine ⟨_, ⟨rfl, trivial⟩, tripRel_setRel h ?_⟩
  rw [hkey, keyRel_kt (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ktMap, if_true]
    rw [Option.some.injEq, ← nestN_succ' t (3 * m) _]; rfl
  · exact uniP_of_pev_none (pev_app2_none_l (pev_app2_none_l h0)) (pev_app2_none_l (pev_app2_none_l h1))
  · rw [show SymTerm.app2 (.ibin .add t) (nestN t (3 * m) (.app2 (.ibin .add t) X (.const 1))) (.const 1) =
      nestN t (3 * m + 1) (.app2 (.ibin .add t) X (.const 1)) from rfl]
    exact uniP_nestN (pev_app2_none_l h0) (pev_app2_none_l h1) _

/-- The loop guard's compare of the counter. -/
theorem ktSetp45_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {cmp : Cmp} {t t' : ITy} {d : Reg .pred} {r : Reg (.bits t.width)} {c : ℤ} {X : SymTerm}
    (hkey : (tyCode .pred, d.idx) = (0, 45))
    (hxa : a.get (.bits t.width) r.idx = .app2 (.ibin .add t') X (.const 1))
    (hxb : b.get (.bits t.width) r.idx = nestN t' (3 * m) (.app2 (.ibin .add t') X (.const 1)))
    (h0 : Sol.Tc.Poly.pev C0 X = none) (h1 : Sol.Tc.Poly.pev (CT 0) X = none)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.setp cmp t d (.reg r) (.imm c)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.setp cmp t d (.reg r) (.imm c)) D = some (b', rs) ∧ TripRel m a' b' := by
  obtain ⟨g', p', q', hy⟩ := nestN_app2 (t := t') (g := .ibin .add t') (p := X) (q := .const 1) (3 * m)
  have hmk : pureMk2 (.setp cmp t) (nestN t' (3 * m) (.app2 (.ibin .add t') X (.const 1)))
      (.const (c % 2 ^ t.width.bits)) = .app2 (.setp cmp t) (nestN t' (3 * m) (.app2 (.ibin .add t') X (.const 1)))
      (.const (c % 2 ^ t.width.bits)) := by rw [hy, mk2_setp_app2_const]
  simp only [pureStepInstr, PureRegs.opnd, hxa, mk2_setp_app2_const, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [pureStepInstr, PureRegs.opnd, hxb, hmk]
  refine ⟨_, rfl, tripRel_setRel h ?_⟩
  rw [hkey, keyRel_kt (by decide)]
  refine ⟨by simp [ktMap], ?_, ?_⟩
  · exact uniP_of_pev_none (pev_app2_none_l (pev_app2_none_l h0)) (pev_app2_none_l (pev_app2_none_l h1))
  · exact uniP_of_pev_none (pev_app2_none_l (pev_nestN_none (pev_app2_none_l h0) _))
      (pev_app2_none_l (pev_nestN_none (pev_app2_none_l h1) _))

/-- The copy-issue test of the trip register against the tile-count term. -/
theorem ktSetp43_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {cmp : Cmp} {t : ITy} {d : Reg .pred} {r₁ r₂ : Reg (.bits t.width)} {z : ℤ} {g : Fn2} {p q : SymTerm}
    (hkey : (tyCode .pred, d.idx) = (0, 43))
    (hza : a.get (.bits t.width) r₁.idx = .const z) (hzb : b.get (.bits t.width) r₁.idx = .const (z + 3 * m))
    (hRa : a.get (.bits t.width) r₂.idx = .app2 g p q) (hRb : b.get (.bits t.width) r₂.idx = .app2 g p q)
    (hR : rn (ρL (768 * m)) (.app2 g p q) = .app2 g p q)
    (hu0 : uniP (.app2 (.setp cmp t) (.const z) (.app2 g p q)) = .app2 (.setp cmp t) (.const z) (.app2 g p q))
    (hu1 : uniP (.app2 (.setp cmp t) (.const (z + 3 * m)) (.app2 g p q)) =
      .app2 (.setp cmp t) (.const (z + 3 * m)) (.app2 g p q))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.setp cmp t d (.reg r₁) (.reg r₂)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.setp cmp t d (.reg r₁) (.reg r₂)) D = some (b', rs) ∧ TripRel m a' b' := by
  simp only [pureStepInstr, PureRegs.opnd, hza, hRa, mk2_setp_const_app2, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [pureStepInstr, PureRegs.opnd, hzb, hRb, mk2_setp_const_app2]
  refine ⟨_, rfl, tripRel_setRel h ?_⟩
  rw [hkey, keyRel_kt (by decide)]
  refine ⟨?_, hu0, hu1⟩
  simp only [ktMap, hR]
  rfl

/-- Check: the loop counter's increment, its term of the expected shape. -/
def ktIncOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .ibin .add t d (.reg r) (.imm c) =>
      decide (tyCode (.bits t.width) = 3) && d.idx == 630 && r.idx == 630 && decide (c % 2 ^ t.width.bits = 1) &&
      match a.get (.bits t.width) r.idx with
      | .app2 (.ibin .add t') X (.const o) => decide (o = 1) && decide (t' = t) &&
          isTotalInt defVS (.app2 (.ibin .add t') X (.const o)) &&
          isIntOnly defVS (.app2 (.ibin .add t') X (.const o)) &&
          (Sol.Tc.Poly.pev C0 X).isNone && (Sol.Tc.Poly.pev (CT 0) X).isNone
      | _ => false
  | _ => false

theorem ktIncOK_sound {a : PureRegs} {gi : GInstr} (hok : ktIncOK a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [ktIncOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i t d rr c hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hty, hd⟩, hr⟩, hc⟩, hok⟩ := hok
    split at hok
    · rename_i t' X o hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hok
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, htot⟩, hio⟩, h0⟩, h1⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hkr : (tyCode (.bits t'.width), rr.idx) = (3, 630) := by rw [hty, hr]
      have hy := h.2.2 (.bits t'.width) rr.idx
      rw [hkr, keyRel_kt (by decide), hx] at hy
      have hxb : b.get (.bits t'.width) rr.idx = nestN t' (3 * m) (.app2 (.ibin .add t') X (.const 1)) := by
        have := hy.1; simp only [ktMap, if_true, Option.some.injEq] at this; exact this.symm
      obtain ⟨b', hb', hr'⟩ := Sol.TcAnyM.ktInc_stepInstr h (by rw [hty, hd]) hc hx hxb htot hio h0 h1 has
      exact ⟨b', rs, hb', hr'⟩
    · cases hok
  · cases hok

/-- Check: the loop guard's compare of the counter, the counter's term of the expected shape. -/
def kt45OK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp _ t d (.reg r) (.imm _) =>
      d.idx == 45 && decide (tyCode (.bits t.width) = 3) && r.idx == 630 &&
      match a.get (.bits t.width) r.idx with
      | .app2 (.ibin .add _) X (.const o) => decide (o = 1) &&
          (Sol.Tc.Poly.pev C0 X).isNone && (Sol.Tc.Poly.pev (CT 0) X).isNone
      | _ => false
  | _ => false

theorem kt45OK_sound {a : PureRegs} {gi : GInstr} (hok : kt45OK a gi = true) {b : PureRegs} (h : TripRel m a b)
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [kt45OK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d rr c hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hd, hty⟩, hr⟩, hok⟩ := hok
    split at hok
    · rename_i t' X o hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hok
      obtain ⟨⟨rfl, h0⟩, h1⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hkr : (tyCode (.bits t.width), rr.idx) = (3, 630) := by rw [hty, hr]
      have hy := h.2.2 (.bits t.width) rr.idx
      rw [hkr, keyRel_kt (by decide), hx] at hy
      have hxb : b.get (.bits t.width) rr.idx = nestN t' (3 * m) (.app2 (.ibin .add t') X (.const 1)) := by
        have := hy.1; simp only [ktMap, if_true, Option.some.injEq] at this; exact this.symm
      obtain ⟨b', hb', hr'⟩ := Sol.TcAnyM.ktSetp45_stepInstr h (by rw [hd]; rfl) hx hxb h0 h1 has
      exact ⟨b', rs, hb', hr'⟩
    · cases hok
  · cases hok

/-- Check: the copy-issue test, the trip register a constant and the tile-count term a fixed sum whose
compares stay fixed under the rewrite for every shift up to `Mmax`. -/
def kt43OK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp cmp t d (.reg r₁) (.reg r₂) =>
      d.idx == 43 && decide (tyCode (.bits t.width) = 3) && r₁.idx == 668 &&
      plainKeyBM (tyCode (.bits t.width), r₂.idx) && !IsAcc (a.get (.bits t.width) r₂.idx) &&
      symTermEq (rn (ρL 768) (a.get (.bits t.width) r₂.idx)) (a.get (.bits t.width) r₂.idx) &&
      match a.get (.bits t.width) r₁.idx, a.get (.bits t.width) r₂.idx with
      | .const z, .app2 g p q => (List.range (Mmax + 1)).all fun j =>
          symTermEq (uniP (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q)))
            (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q))
      | _, _ => false
  | _ => false

theorem kt43OK_sound {a : PureRegs} {gi : GInstr} (hok : kt43OK a gi = true) (hm : m ≤ Mmax) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [kt43OK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d r₁ r₂ hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', symTermEq_eq_beq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hd, hty⟩, hr₁⟩, hp⟩, hacc⟩, hfix⟩, hok⟩ := hok
    split at hok
    · rename_i z g p q hz hR
      have hu : ∀ j, j ≤ Mmax → uniP (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q)) =
          .app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q) := by
        intro j hj
        have := List.all_eq_true.mp hok j (List.mem_range.mpr (by omega))
        simpa [symTermEq_eq_beq] using this
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      have hzb : b.get (.bits t.width) r₁.idx = .const (z + 3 * m) := by
        have hy := h.2.2 (.bits t.width) r₁.idx
        rw [hz, hty, hr₁] at hy
        unfold KeyRel at hy
        simp only [if_true] at hy
        obtain ⟨z', e1, e2⟩ := hy
        cases e1; rw [hr₁]; exact e2
      rw [hR] at hfix hacc
      have hRm := Sol.TcAnyM.rn_fix_any hfix (768 * m)
      have hRb : b.get (.bits t.width) r₂.idx = .app2 g p q := by
        rw [Sol.TcAnyM.get_rn_of_plain h (plainKeyM_of hp) (by rw [hR]; exact hacc), hR, hRm]
      obtain ⟨b', hb', hr'⟩ := Sol.TcAnyM.ktSetp43_stepInstr h (by rw [hd]; rfl) hz hzb hR hRb hRm
        (by have := hu 0 (by omega); simpa using this) (hu m hm) has
      exact ⟨b', rs, hb', hr'⟩
    · cases hok
  · cases hok

/-- Check: a K guard numbered 3 to 5, on its own register, not negated. -/
def ktGuardOKM (a : PureRegs) (g : Guard) : Bool :=
  !g.neg && (g.pred.idx == 45 || g.pred.idx == 43) &&
  match K.kGuard (a.get .pred g.pred.idx) with
  | some e => decide (3 ≤ e.2) && decide (e.2 ≤ 5)
  | none => false

theorem cnt_succ (j : Nat) : cnt (j + 1) = .app2 (.ibin .add ⟨.s, .w32⟩) (cnt j) (.const 1) := rfl

theorem nestN_cnt (j k : Nat) : nestN ⟨.s, .w32⟩ k (cnt j) = cnt (j + k) := by
  simp only [cnt, incs_eq_nestN, nestN_add]

theorem rn_g43R (d : Nat) :
    rn (ρL d) (.app2 (.ibin .add ⟨.u, .w64⟩) (.const 1)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 12 .w32)) (.const 6)) (.const 3))) =
    (.app2 (.ibin .add ⟨.u, .w64⟩) (.const 1)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 12 .w32)) (.const 6)) (.const 3))) := by
  simp [rn, ρL]

/-- The K guards decide alike on both sides while the right side's numbers stay below the tile count. -/
theorem ktGuardOKM_sound {T : Nat} {a b : PureRegs} {g : Guard} (hok : ktGuardOKM a g = true) (h : TripRel m a b)
    (hT : 3 * m + 8 ≤ T) (h4 : T ≤ 1003) : decS T (a.guard g) = decS T (b.guard g) := by
  simp only [ktGuardOKM, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hneg, hidx⟩, hok⟩ := hok
  split at hok
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨e3, e5⟩ := hok
    have ha := K.kGuard_sound he
    simp only [PureRegs.guard, hneg, Bool.false_eq_true, if_false]
    obtain ⟨bk, j⟩ := e
    simp only at e3 e5
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hy := h.2.2 .pred g.pred.idx
    rw [ha] at hy ⊢
    rcases hidx with hi | hi <;> rw [hi] at hy <;>
      rw [show tyCode Ty.pred = 0 from rfl, keyRel_kt (by decide)] at hy <;> obtain ⟨hy, -, -⟩ := hy <;>
      cases bk <;> simp only [K.kTerm, ktMap, g45, g43, cnt_succ] at hy ⊢ <;> try simp at hy
    · -- the loop guard on its register
      rw [hi, ← hy, ← cnt_succ, nestN_cnt]
      rw [show SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (cnt (j' + 1 + 3 * m)) (.const 0) = g45 (j' + 1 + 3 * m) from rfl,
        show SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (cnt (j' + 1)) (.const 0) = g45 (j' + 1) from rfl,
        decS_g45 (by omega) h4 (by omega), decS_g45 (by omega) h4 (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
    · -- the copy-issue test on its register
      rw [hi, ← hy, show ρL (768 * m) (.param 12 .w32) = .param 12 .w32 from rfl]
      have e : (j' : Int) + 1 + 3 * (m : Int) = ((j' + 1 + 3 * m : Nat) : Int) := by push_cast; ring
      rw [e]
      rw [show SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.const ((j' + 1 + 3 * m : Nat) : Int)) _ = g43 (j' + 1 + 3 * m)
          from rfl, show SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.const ((j' + 1 : Nat) : Int)) _ = g43 (j' + 1) from rfl,
        decS_g43 (by omega) h4 (by omega) (by omega), decS_g43 (by omega) h4 (by omega) (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
  · cases hok

end Sol.TcAnyM
