import Sol.TcAnyM.PlainStep

/-! # Counter and offset instructions under the three-trip shift

The loop's counters and offsets are constants, `δ` larger three trips on. Adding a constant to one
gives constants again, `δ` apart, while no wrap-around comes between. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
variable {m : Nat}
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal

theorem read_emod (t : ITy) (z : ℤ) : t.read z % 2 ^ t.width.bits = z % 2 ^ t.width.bits := by
  unfold ITy.read
  split_ifs
  · unfold toSigned; split_ifs
    · exact Int.sub_emod_right z (2 ^ t.width.bits)
    · rfl
  · rfl

/-- Adding `c` to `z` and to `z + δ` (at width `t`): `δ` apart when the first sum plus `δ` does not wrap. -/
theorem add_shift (t : ITy) (z c δ : ℤ) (h : (t.read z + t.read c) % 2 ^ t.width.bits + δ < 2 ^ t.width.bits)
    (hδ : 0 ≤ δ) :
    (t.read (z + δ) + t.read c) % 2 ^ t.width.bits = (t.read z + t.read c) % 2 ^ t.width.bits + δ := by
  have hp : (0 : ℤ) < 2 ^ t.width.bits := by positivity
  have e1 : (t.read (z + δ) + t.read c) % 2 ^ t.width.bits = (z + δ + c) % 2 ^ t.width.bits := by
    rw [Int.add_emod, read_emod, read_emod, ← Int.add_emod]
  have e2 : (t.read z + t.read c) % 2 ^ t.width.bits = (z + c) % 2 ^ t.width.bits := by
    rw [Int.add_emod, read_emod, read_emod, ← Int.add_emod]
  rw [e1, e2]
  rw [e2] at h
  have : z + δ + c = (z + c) + δ := by ring
  rw [this, Int.add_emod, Int.emod_eq_of_lt hδ (by
    have := Int.emod_nonneg (z + c) (ne_of_gt hp)
    omega)]
  exact Int.emod_eq_of_lt (by have := Int.emod_nonneg (z + c) (ne_of_gt hp); omega) h

theorem tripRel_setRel {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} {va vb : SymTerm}
    (hk : KeyRel m (tyCode τ, i) va vb) : TripRel m (a.set τ i va) (b.set τ i vb) := by
  obtain ⟨hb0, hks, hr⟩ := h
  refine ⟨hb0, keys_assocSet _ _ hks _ _ _, ?_⟩
  intro τ' j
  rw [get_set, get_set]
  split
  · rename_i he; rw [beq_iff_eq.mp he]; exact hk
  · exact hr τ' j

theorem mk2_add_const (t : ITy) (x y : ℤ) :
    mk2 (.ibin .add t) (.const x) (.const y) = .const ((t.read x + t.read y) % 2 ^ t.width.bits) := by
  simp [mk2, Fn2.eval, IBin.eval]

/-- A counter step `d ← r + c`: constants `δ` apart before, constants `δ` apart after. -/
theorem inc_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {t : ITy} {d r : Reg (.bits t.width)} {c z δ : ℤ}
    (hza : a.get (.bits t.width) r.idx = .const z) (hzb : b.get (.bits t.width) r.idx = .const (z + δ))
    (hk : ∀ z', KeyRel m (tyCode (.bits t.width), d.idx) (.const z') (.const (z' + δ))) (hδ : 0 ≤ δ)
    (hw : (t.read z + t.read (c % 2 ^ t.width.bits)) % 2 ^ t.width.bits + δ < 2 ^ t.width.bits)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.ibin .add t d (.reg r) (.imm c)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.ibin .add t d (.reg r) (.imm c)) D = some (b', rs) ∧ TripRel m a' b' := by
  simp only [pureStepInstr, PureRegs.opnd, hza, pureMk2_eq, mk2_add_const] at ha
  simp only [pureStepInstr, PureRegs.opnd, hzb, pureMk2_eq, mk2_add_const]
  simp only [isTotalInt, isIntOnly, Bool.and_self, if_true, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
  rw [add_shift t z _ δ hw hδ]
  exact tripRel_setRel h (hk _)

theorem opnd_reg (pr : PureRegs) {τ : Ty} (x : Reg τ) : pr.opnd (.reg x) = pr.get τ x.idx := rfl

/-- A comparison of a counter with a constant: where it decides alike at `z` and `z + δ`, both sides
write the same predicate. -/
theorem setp_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {cmp : Cmp} {t : ITy} {d : Reg .pred} {r : Reg (.bits t.width)} {y : Operand (.bits t.width)} {z δ k : ℤ}
    (hza : a.get (.bits t.width) r.idx = .const z) (hzb : b.get (.bits t.width) r.idx = .const (z + δ))
    (hya : a.opnd y = .const k) (hyb : b.opnd y = .const k)
    (hkd : PlainKeyM (tyCode .pred, d.idx))
    (hc : Fn2.eval (.setp cmp t) z k = Fn2.eval (.setp cmp t) (z + δ) k)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.setp cmp t d (.reg r) y) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.setp cmp t d (.reg r) y) D = some (b', rs) ∧ TripRel m a' b' := by
  simp only [pureStepInstr, opnd_reg, hza, hya, pureMk2_eq, Option.some.injEq, Prod.mk.injEq] at ha
  simp only [pureStepInstr, opnd_reg, hzb, hyb, pureMk2_eq]
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, rfl, ?_⟩
  have e : mk2 (.setp cmp t) (.const (z + δ)) (.const k) = rn (ρL (768 * m)) (mk2 (.setp cmp t) (.const z) (.const k)) := by
    simp only [mk2, ← hc]
    cases Fn2.eval (.setp cmp t) z k <;> simp [Fn2.isData]
  rw [e]
  exact tripRel_set h hkd _

/-- The global offset from the column offset: `d ← r · c` widened; `δ` apart becomes `c δ` apart. -/
theorem mulWide_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {t : ITy} {d : Reg (.bits t.width.dbl)} {r : Reg (.bits t.width)} {c z δ : ℤ}
    (hza : a.get (.bits t.width) r.idx = .const z) (hzb : b.get (.bits t.width) r.idx = .const (z + δ))
    (hw : t.width ≠ .w64) (hr1 : t.read z = z) (hr2 : t.read (z + δ) = z + δ)
    (hr3 : t.read (c % 2 ^ t.width.bits) = c % 2 ^ t.width.bits)
    (hz : 0 ≤ z) (hzδ : z + δ < 2 ^ t.width.bits) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c % 2 ^ t.width.bits) (hfit : (z + δ) * (c % 2 ^ t.width.bits) < 2 ^ t.width.dbl.bits)
    (hk : ∀ z', KeyRel m (tyCode (.bits t.width.dbl), d.idx) (.const z') (.const (z' + δ * (c % 2 ^ t.width.bits))))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.mulWide t d (.reg r) (.imm c)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.mulWide t d (.reg r) (.imm c)) D = some (b', rs) ∧ TripRel m a' b' := by
  have hp : (0 : ℤ) < 2 ^ t.width.bits := by positivity
  have hcm : c % 2 ^ t.width.bits < 2 ^ t.width.bits := Int.emod_lt_of_pos _ hp
  simp only [pureStepInstr, PureRegs.opnd, hza, pureMk2_eq, mk2, Fn2.eval, hw, if_false, Option.map_some]
    at ha
  simp only [pureStepInstr, PureRegs.opnd, hzb, pureMk2_eq, mk2, Fn2.eval, hw, if_false]
  simp only [isIntOnly, if_true, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
  have hz' : z < 2 ^ t.width.bits := by omega
  rw [hr2, hr1, hr3]
  have hq : (0 : ℤ) < 2 ^ t.width.dbl.bits := by positivity
  have h1 : z * (c % 2 ^ t.width.bits) % 2 ^ t.width.dbl.bits = z * (c % 2 ^ t.width.bits) :=
    Int.emod_eq_of_lt (by positivity) (by nlinarith)
  have h2 : (z + δ) * (c % 2 ^ t.width.bits) % 2 ^ t.width.dbl.bits = (z + δ) * (c % 2 ^ t.width.bits) :=
    Int.emod_eq_of_lt (by nlinarith) hfit
  rw [h1, h2, show (z + δ) * (c % 2 ^ t.width.bits) = z * (c % 2 ^ t.width.bits) + δ * (c % 2 ^ t.width.bits) by ring]
  exact tripRel_setRel h (hk _)

theorem mk2_add_reg_const {t : ITy} {X : SymTerm} {z : ℤ} (hc : ∀ c, X ≠ .const c) (hu : X ≠ .unknown) (hz : z ≠ 0) :
    mk2 (.ibin .add t) X (.const z) = .app2 (.ibin .add t) X (.const z) := by
  cases X <;> simp_all [mk2]

theorem keyRel_addr {k : RegKey} (hk : addrKey k = true) {t : ITy} {X : SymTerm} {c : ℤ}
    (hua : Sol.TcKS.GemmRunG.uniP (.app2 (.ibin .add t) X (.const c)) = .app2 (.ibin .add t) X (.const c))
    (hub : Sol.TcKS.GemmRunG.uniP (.app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m))) =
      .app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m))) :
    KeyRel m k (.app2 (.ibin .add t) X (.const c)) (.app2 (.ibin .add t) (rn (ρL (768 * m)) X) (.const (c + 384 * m))) := by
  obtain ⟨k1, k2⟩ := k
  simp only [addrKey, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨rfl, h1⟩, h2⟩ := hk
  unfold KeyRel
  have n1 : ¬((4, k2) = (3, 668) ∨ (4, k2) = (3, 630)) := by simp
  have n2 : (4, k2) ≠ (3, 631) := by simp
  have n3 : (4, k2) ≠ (4, 60) := by simp; omega
  have n4 : addrKey (4, k2) = true := by simp [addrKey]; omega
  simp only [n1, n2, n3, n4, if_false, if_true]
  exact ⟨t, X, c, rfl, rfl, hua, hub⟩

/-- An address sum `d ← base + offset`: a plain base, the global offset `384` on, the address `384` on in
its constant, given that the register rewrite leaves both sums alone. -/
theorem addr_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {t : ITy} {d rb ro : Reg (.bits t.width)} {z : ℤ}
    (hdV : ∀ v, paramSpecIntVar ps (ρL (768 * m) v) = paramSpecIntVar ps v)
    (hkb : PlainKeyM (tyCode (.bits t.width), rb.idx)) (hnacc : IsAcc (a.get (.bits t.width) rb.idx) = false)
    (hza : a.get (.bits t.width) ro.idx = .const z) (hzb : b.get (.bits t.width) ro.idx = .const (z + 384 * m))
    (hkd : addrKey (tyCode (.bits t.width), d.idx) = true)
    (hXc : ∀ c, a.get (.bits t.width) rb.idx ≠ .const c) (hXu : a.get (.bits t.width) rb.idx ≠ .unknown)
    (hz0 : 0 < z)
    (hua : Sol.TcKS.GemmRunG.uniP (.app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const z)) =
      .app2 (.ibin .add t) (a.get (.bits t.width) rb.idx) (.const z))
    (hub : Sol.TcKS.GemmRunG.uniP (.app2 (.ibin .add t) (rn (ρL (768 * m)) (a.get (.bits t.width) rb.idx)) (.const (z + 384 * m))) =
      .app2 (.ibin .add t) (rn (ρL (768 * m)) (a.get (.bits t.width) rb.idx)) (.const (z + 384 * m)))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.ibin .add t d (.reg rb) (.reg ro)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.ibin .add t d (.reg rb) (.reg ro)) D = some (b', rs) ∧ TripRel m a' b' := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have hbX : b.get (.bits t.width) rb.idx = rn (ρL (768 * m)) (a.get (.bits t.width) rb.idx) := by
    rcases plain_get h hkb with ⟨hx, -⟩ | ⟨-, hx⟩
    · rw [hnacc] at hx; cases hx
    · exact hx
  have hXc' : ∀ c, rn (ρL (768 * m)) (a.get (.bits t.width) rb.idx) ≠ .const c := fun c e => hXc c (rn_eq_const.mp e)
  have hXu' : rn (ρL (768 * m)) (a.get (.bits t.width) rb.idx) ≠ .unknown := fun e => hXu (rn_eq_unknown.mp e)
  simp only [pureStepInstr, opnd_reg, hza, pureMk2_eq, mk2_add_reg_const hXc hXu (ne_of_gt hz0)] at ha
  have hb0 : z + 384 * (m : Int) ≠ 0 := by omega
  have mB := mk2_add_reg_const (t := t) hXc' hXu' hb0
  simp only [pureStepInstr, opnd_reg, hzb, hbX, pureMk2_eq, mB]
  split_ifs at ha with c1 c2
  · simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [isIntOnly, isTotalInt, Bool.and_true] at c1 ⊢
    simp only [isTotalInt_rn hdV, isIntOnly_rn hdV, c1, Bool.and_self, if_true]
    exact ⟨_, rfl, tripRel_setRel h (keyRel_addr hkd hua hub)⟩
  all_goals simp_all

end Sol.TcAnyM
