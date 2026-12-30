import Sol.TcAnyS.TcShift
import Sol.TcAnyM.TabM
import Sol.TcAnyM.ShiftStep
import Sol.TcAnyM.Lift

/-! # Tensor-core instructions keep the three-trip relation

`ldmatrix` and `mma.sync` write tensor-core results, three occurrences on on the right: the renamed
values, so the relation holds on their plain destinations. `cp.async` writes no register; on the right
it runs too, its shared address renamed and its source 384 on. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
variable {m M : Nat}
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc

theorem tripRel_setTcP {a b : PureRegs} (h : TripRel m a b) (site role n : Nat) (ds : List (Reg B32))
    (hs : 399 ≤ site) (hr : 4 ≤ role) (hr' : role < 16) (hk : ∀ d ∈ ds, PlainKeyM (tyCode B32, d.idx)) :
    TripRel m (setTcP a site role n ds) (setTcP b site role (n + 3 * m) ds) := by
  unfold setTcP
  suffices ∀ (l : List (Reg B32 × Nat)) (a b : PureRegs), TripRel m a b → (∀ p ∈ l, p.1 ∈ ds) →
      TripRel m (l.foldl (fun p (x : Reg B32 × Nat) => p.set B32 x.1.idx (.var (tcVar site role x.2 n))) a)
        (l.foldl (fun p (x : Reg B32 × Nat) => p.set B32 x.1.idx (.var (tcVar site role x.2 (n + 3 * m)))) b) by
    exact this _ a b h (fun p hp => (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _)
  intro l
  induction l with
  | nil => intro a b h _; exact h
  | cons x l ih =>
    intro a b h hl
    simp only [List.foldl_cons]
    apply ih _ _ _ (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have e : SymTerm.var (tcVar site role x.2 (n + 3 * m)) = rn (ρL (768 * m)) (.var (tcVar site role x.2 n)) := by
      simp only [rn_var]; rw [show 768 * m = 256 * (3 * m) by ring, tcVar_ρL (3 * m) site role x.2 n hs hr hr']
    rw [e]
    exact tripRel_set h (hk _ (hl x (List.mem_cons_self))) _

theorem isTotalInt_shiftSN {d : Var → Bool} (hd : ∀ v, d (ρL (768 * m) v) = d v) {S S' : SymTerm}
    (h : shiftSN m S = some S') : isTotalInt d S' = isTotalInt d S := by
  unfold shiftSN at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [isTotalInt, isTotalInt_rn hd, divSafe]
  · cases h

/-- `cp.async` three occurrences on: it runs on the right too (it writes no register). -/
theorem tcCase_cpa_shift {T : TcCfg} {defV : Var → Bool} (hdV : ∀ v, defV (ρL (768 * m) v) = defV v)
    {a b : PureRegs} {gi : GInstr} {dA : Address B32} {sA : Address B64} {x : Nat} {o : Operand B32}
    (hg : gi.guard = none) (hi : gi.instr = .cpAsync dA sA x (some o))
    (n₀ : Nat) (hocc₀ : occOf T.K a gi.site = some n₀) (hocc : occOf T.K b gi.site = some (n₀ + 3 * m))
    (htab : ∀ D S z, T.cpa.lookup (gi.site, n₀) = some (D, S, z) →
      ∃ S', shiftSN m S = some S' ∧ T.cpa.lookup (gi.site, n₀ + 3 * m) = some (rn (ρL (768 * m)) D, S', z))
    (hD : b.addr dA = rn (ρL (768 * m)) (a.addr dA)) (hS : shiftSN m (a.addr sA) = some (b.addr sA))
    (ho : b.opnd o = a.opnd o)
    {r : PureExecResult} (h : tcCase T defV a gi = some r) :
    r.regs = a ∧ r.mayExit = false ∧ ∃ r', tcCase T defV b gi = some r' ∧ r'.regs = b ∧ r'.mayExit = false := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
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
    · rw [isTotalInt_shiftSN hdV hS]; exact h3
    · rw [ho]; exact h5

theorem addr_agree {a b : PureRegs} (hb : a.base = b.base) {τ : Ty} (x : Address τ) (h : AgreeOn x.regs a b) :
    a.addr x = b.addr x := by
  cases τ with
  | pred => cases x <;> rfl
  | bits w =>
    cases x with
    | reg r off =>
      have e : a.get (.bits w) r.idx = b.get (.bits w) r.idx := h (.bits w, r.idx) (by simp [Address.regs])
      simp only [PureRegs.addr, e]
    | imm z => rfl
    | wide r off =>
      have e : a.get (.bits .w64) r.idx = b.get (.bits .w64) r.idx := h (.bits .w64, r.idx) (by simp [Address.regs])
      simp only [PureRegs.addr, e]
    | shared off => simp [PureRegs.addr, PureRegs.sharedAddr, hb]

/-- On a plain source holding no accumulator, the right side holds the renamed value. -/
theorem get_rn_of_plain {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : PlainKeyM (tyCode τ, i))
    (hn : IsAcc (a.get τ i) = false) : b.get τ i = rn (ρL (768 * m)) (a.get τ i) := by
  rcases plain_get h hk with ⟨hx, -⟩ | ⟨-, hx⟩
  · rw [hn] at hx; cases hx
  · exact hx

open Sol.TcKS.GemmRunG in
theorem iex_tc {gi : GInstr} (hg : gi.guard = none) (hk : isTcI gi.instr = true) (pr : PureRegs) :
    iexX M pr gi = tcCase (TLx M) (paramSpecIntVar Sol.TcKS.GemmRun.ps) pr gi := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg hk; subst hg
  unfold iexX Sol.Tc.SymTc.pathExecT
  cases i <;> simp only [isTcI, Bool.false_eq_true] at hk
  all_goals rfl

open Sol.TcKS.GemmRunG in
/-- The executor obligation at an `ldmatrix` or `mma.sync`. -/
theorem iex_sim_tcRes {gi : GInstr} (hg : gi.guard = none) (htc : isTcI gi.instr = true)
    (hnc : ∀ dA sA x o, gi.instr ≠ .cpAsync dA sA x o) (hs : 399 ≤ gi.site)
    {a b : PureRegs} (h : TripRel m a b) (hbase : rn (ρL (768 * m)) a.base = a.base)
    (hsrc : ∀ p ∈ gi.instr.srcs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hdst : ∀ p ∈ gi.instr.dsts, PlainKeyM (tyCode p.1, p.2))
    (n₀ : Nat) (hocc₀ : occOf (TLx M).K a gi.site = some n₀) (hocc : occOf (TLx M).K b gi.site = some (n₀ + 3 * m))
    (hldm : ∀ A, (TLx M).ldm.lookup (gi.site, n₀) = some A → (TLx M).ldm.lookup (gi.site, n₀ + 3 * m) = some (rn (ρL (256 * (3 * m))) A))
    (hmma : ∀ As Bs Cs, (TLx M).mma.lookup (gi.site, n₀) = some (As, Bs, Cs) →
      (TLx M).mma.lookup (gi.site, n₀ + 3 * m) = some (As.map (rn (ρL (256 * (3 * m)))), Bs.map (rn (ρL (256 * (3 * m)))),
        Cs.map (rn (ρL (256 * (3 * m))))))
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  have e3 : 256 * (3 * m) = 768 * m := by ring
  have hdV : ∀ v, paramSpecIntVar Sol.TcKS.GemmRun.ps (ρL (256 * (3 * m)) v) = paramSpecIntVar Sol.TcKS.GemmRun.ps v := by
    rw [e3]; exact hL.cls (by intros; rfl)
  rw [iex_tc hg htc] at ha ⊢
  have hget : ∀ r : Reg B32, (B32, r.idx) ∈ gi.instr.srcs →
      b.get B32 r.idx = rn (ρL (256 * (3 * m))) (a.get B32 r.idx) := by
    intro r hr
    obtain ⟨hk, hn⟩ := hsrc _ hr
    rw [e3]; exact get_rn_of_plain h hk hn
  have haddr : ∀ {τ : Ty} (x : Address τ), x.regs ⊆ gi.instr.srcs →
      b.addr x = rn (ρL (256 * (3 * m))) (a.addr x) := by
    intro τ x hx
    rw [e3, ← addr_rn hL.inj hL.initReg]
    symm
    apply addr_agree
    · simp only [rnR]; rw [hbase]; exact h.1
    · intro p hp
      obtain ⟨hk, hn⟩ := hsrc _ (hx hp)
      rw [get_rn hL.initReg]
      exact (get_rn_of_plain h hk hn).symm
  obtain ⟨site, role, n, ds, hr1, hr2, rfl, hds, rfl, hb⟩ :=
    tcCase_shift (3 * m) hdV hs n₀ hocc₀ hocc hldm hmma haddr hget hnc ha
  refine ⟨_, hb, tripRel_setTcP h _ _ _ _ hs hr1 hr2 (fun d hd => hdst _ (hds d hd)), rfl⟩

end Sol.TcAnyM
