import Sol.TcAny.PlainStep

/-! # Counter and offset instructions under the three-trip shift

The loop's counters and offsets are constants, `δ` larger three trips on. Adding a constant to one
gives constants again, `δ` apart, while no wrap-around comes between. -/

namespace Sol.TcAny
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

theorem tripRel_setRel {a b : PureRegs} (h : TripRel a b) {τ : Ty} {i : Nat} {va vb : SymTerm}
    (hk : KeyRel (tyCode τ, i) va vb) : TripRel (a.set τ i va) (b.set τ i vb) := by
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
theorem inc_stepInstr {a b : PureRegs} (h : TripRel a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {t : ITy} {d r : Reg (.bits t.width)} {c z δ : ℤ}
    (hza : a.get (.bits t.width) r.idx = .const z) (hzb : b.get (.bits t.width) r.idx = .const (z + δ))
    (hk : ∀ z', KeyRel (tyCode (.bits t.width), d.idx) (.const z') (.const (z' + δ))) (hδ : 0 ≤ δ)
    (hw : (t.read z + t.read (c % 2 ^ t.width.bits)) % 2 ^ t.width.bits + δ < 2 ^ t.width.bits)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.ibin .add t d (.reg r) (.imm c)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.ibin .add t d (.reg r) (.imm c)) D = some (b', rs) ∧ TripRel a' b' := by
  simp only [pureStepInstr, PureRegs.opnd, hza, pureMk2_eq, mk2_add_const] at ha
  simp only [pureStepInstr, PureRegs.opnd, hzb, pureMk2_eq, mk2_add_const]
  simp only [isTotalInt, isIntOnly, Bool.and_self, if_true, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
  rw [add_shift t z _ δ hw hδ]
  exact tripRel_setRel h (hk _)

end Sol.TcAny
