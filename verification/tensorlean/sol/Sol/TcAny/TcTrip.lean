import Sol.TcAny.TcShift
import Sol.TcAny.K512Tab
import Sol.TcAny.ShiftStep

/-! # Tensor-core instructions keep the three-trip relation

`ldmatrix` and `mma.sync` write tensor-core results, three occurrences on on the right: the renamed
values, so the relation holds on their plain destinations. `cp.async` writes no register; on the right
it runs too, its shared address renamed and its source 384 on. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc

theorem tripRel_setTcP {a b : PureRegs} (h : TripRel a b) (site role n : Nat) (ds : List (Reg B32))
    (hs : 399 ≤ site) (hr : 4 ≤ role) (hr' : role < 16) (hk : ∀ d ∈ ds, PlainKey (tyCode B32, d.idx)) :
    TripRel (setTcP a site role n ds) (setTcP b site role (n + 3) ds) := by
  unfold setTcP
  suffices ∀ (l : List (Reg B32 × Nat)) (a b : PureRegs), TripRel a b → (∀ p ∈ l, p.1 ∈ ds) →
      TripRel (l.foldl (fun p (x : Reg B32 × Nat) => p.set B32 x.1.idx (.var (tcVar site role x.2 n))) a)
        (l.foldl (fun p (x : Reg B32 × Nat) => p.set B32 x.1.idx (.var (tcVar site role x.2 (n + 3)))) b) by
    exact this _ a b h (fun p hp => (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _)
  intro l
  induction l with
  | nil => intro a b h _; exact h
  | cons x l ih =>
    intro a b h hl
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have e : SymTerm.var (tcVar site role x.2 (n + 3)) = rn (ρL 768) (.var (tcVar site role x.2 n)) := by
      simp only [rn_var]; rw [show (768 : Nat) = 256 * 3 by rfl, tcVar_ρL 3 site role x.2 n hs hr hr']
    rw [e]
    exact tripRel_set h (hk _ (hl x (List.mem_cons_self))) _

theorem isTotalInt_shiftS {d : Var → Bool} (hd : ∀ v, d (ρL 768 v) = d v) {S S' : SymTerm}
    (h : shiftS S = some S') : isTotalInt d S' = isTotalInt d S := by
  unfold shiftS at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [isTotalInt, isTotalInt_rn hd, divSafe]
  · cases h

/-- `cp.async` three occurrences on: it runs on the right too (it writes no register). -/
theorem tcCase_cpa_shift {T : TcCfg} {defV : Var → Bool} (hdV : ∀ v, defV (ρL 768 v) = defV v)
    {a b : PureRegs} {gi : GInstr} {dA : Address B32} {sA : Address B64} {x : Nat} {o : Operand B32}
    (hg : gi.guard = none) (hi : gi.instr = .cpAsync dA sA x (some o))
    (n₀ : Nat) (hocc₀ : occOf T.K a gi.site = some n₀) (hocc : occOf T.K b gi.site = some (n₀ + 3))
    (htab : ∀ D S z, T.cpa.lookup (gi.site, n₀) = some (D, S, z) →
      ∃ S', shiftS S = some S' ∧ T.cpa.lookup (gi.site, n₀ + 3) = some (rn (ρL 768) D, S', z))
    (hD : b.addr dA = rn (ρL 768) (a.addr dA)) (hS : shiftS (a.addr sA) = some (b.addr sA))
    (ho : b.opnd o = a.opnd o)
    {r : PureExecResult} (h : tcCase T defV a gi = some r) :
    r.regs = a ∧ r.mayExit = false ∧ ∃ r', tcCase T defV b gi = some r' ∧ r'.regs = b ∧ r'.mayExit = false := by
  have hL := ρL_loopRn (d := 768) (by norm_num)
  unfold tcCase at h ⊢
  rw [hg, hi] at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, hocc₀, Option.bind_some, Option.some.injEq] at h
  obtain ⟨⟨D, S, z⟩, hA, h⟩ := h
  obtain ⟨S', hS', hB⟩ := htab D S z hA
  simp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨rfl, rfl, ?_⟩
  simp only [Option.bind_eq_bind, hocc, Option.bind_some, hB]
  simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have e4 : b.addr sA = S' := by rw [h4] at hS; rw [hS'] at hS; exact (Option.some.inj hS).symm
  rw [if_pos]
  · exact ⟨_, rfl, rfl, rfl⟩
  · simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, e4⟩, ?_⟩
    · rw [hD, isTotalInt_rn hdV]; exact h1
    · rw [hD, h2]
    · rw [isTotalInt_shiftS hdV hS]; exact h3
    · rw [ho]; exact h5

end Sol.TcAny
