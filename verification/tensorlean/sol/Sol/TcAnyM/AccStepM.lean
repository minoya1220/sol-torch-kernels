import Sol.TcAnyM.Assemble

/-! # The accumulate step on chain registers

`d ← s + c`: `c` a chain register whose chain's next summand is `s`'s value, `d` a chain register. The
left side's chain grows by `s`, the right side's by `s` renamed: the relation's chain branch holds. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem accStep_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {op : FBin} {mods : FMods} {t : FTy} {d rx ry : Reg (.bits t.width)} {p q T : SymTerm}
    (hkd : accKeyB (tyCode (.bits t.width), d.idx) = true) (hky : accKeyB (tyCode (.bits t.width), ry.idx) = true)
    (hmd : mirB d.idx = false) (hmy : mirB ry.idx = false)
    (hkx : PlainKeyM (tyCode (.bits t.width), rx.idx))
    (hT : a.get (.bits t.width) rx.idx = T) (hTa : IsAcc T = false) (hTu : T ≠ .unknown)
    (hx : a.get (.bits t.width) ry.idx = .app2 (.fbin op mods.recorded t) p q)
    (hn : nextL (chainL (.fbin op mods.recorded t) (.app2 (.fbin op mods.recorded t) p q)).1 = some T)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.fbin op mods t d (.reg rx) (.reg ry)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.fbin op mods t d (.reg rx) (.reg ry)) D = some (b', rs) ∧ TripRel m a' b' := by
  have hrel := h.2.2 (.bits t.width) ry.idx
  have hkx0 := hkx
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, -⟩ := hkx0
  have hy0 : ∃ y, b.get (.bits t.width) ry.idx = y ∧ IsAcc (.app2 (.fbin op mods.recorded t) p q) = true ∧
      accExt m (.app2 (.fbin op mods.recorded t) p q) = some y := by
    obtain ⟨n1, n2, n3, n4, n5⟩ := accKey_other hky
    unfold KeyRel at hrel
    simp only [n1, n2, n3, n4, n5, hky, if_false, if_true, Bool.false_eq_true, hx, hmy, accExtB] at hrel
    exact ⟨_, rfl, hrel⟩
  obtain ⟨y, hyb, hax, hext⟩ := hy0
  obtain ⟨p', q', hy'⟩ := accExt_head hext
  have hay : IsAcc y = true := by rw [hy']; rfl
  have hTb : b.get (.bits t.width) rx.idx = rn (ρL (768 * m)) T := by
    rw [← hT]; exact get_rn_of_plain h hkx (by rw [hT]; exact hTa)
  simp only [pureStepInstr, PureRegs.opnd, pureMk2_eq, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, tripRel_setRel h ?_⟩
  rw [hT, hx, hTb, hyb, mk2_fbin_app (Or.inr hax) hTu (by simp), mk2_fbin_app (Or.inr hay)
    (fun e => hTu (rn_eq_unknown.mp e)) (by rw [hy']; simp)]
  obtain ⟨m1, m2, m3, m4, m5⟩ := accKey_other hkd
  unfold KeyRel
  simp only [m1, m2, m3, m4, m5, hkd, if_false, if_true, Bool.false_eq_true, hmd, accExtB]
  exact ⟨rfl, accExt_step hext hn⟩

/-- The left-nested step: `d ← c + s`, the chain on the left. -/
theorem accStepR_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {op : FBin} {mods : FMods} {t : FTy} {d rx ry : Reg (.bits t.width)} {p q T : SymTerm}
    (hkd : accKeyB (tyCode (.bits t.width), d.idx) = true) (hky : accKeyB (tyCode (.bits t.width), ry.idx) = true)
    (hmd : mirB d.idx = true) (hmy : mirB ry.idx = true)
    (hkx : PlainKeyM (tyCode (.bits t.width), rx.idx))
    (hT : a.get (.bits t.width) rx.idx = T) (hTa : IsAcc T = false) (hTu : T ≠ .unknown)
    (hx : a.get (.bits t.width) ry.idx = .app2 (.fbin op mods.recorded t) p q)
    (hn : nextL (chainR (.fbin op mods.recorded t) (.app2 (.fbin op mods.recorded t) p q)).1 = some T)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.fbin op mods t d (.reg ry) (.reg rx)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.fbin op mods t d (.reg ry) (.reg rx)) D = some (b', rs) ∧ TripRel m a' b' := by
  have hrel := h.2.2 (.bits t.width) ry.idx
  have hy0 : ∃ y, b.get (.bits t.width) ry.idx = y ∧ IsAcc (.app2 (.fbin op mods.recorded t) p q) = true ∧
      accExtM m (.app2 (.fbin op mods.recorded t) p q) = some y := by
    obtain ⟨n1, n2, n3, n4, n5⟩ := accKey_other hky
    unfold KeyRel at hrel
    simp only [n1, n2, n3, n4, n5, hky, if_false, if_true, Bool.false_eq_true, hx, hmy, accExtB] at hrel
    exact ⟨_, rfl, hrel⟩
  obtain ⟨y, hyb, hax, hext⟩ := hy0
  obtain ⟨p', q', hy'⟩ := accExtM_head hext
  have hay : IsAcc y = true := by rw [hy']; rfl
  have hTb : b.get (.bits t.width) rx.idx = rn (ρL (768 * m)) T := by
    rw [← hT]; exact get_rn_of_plain h hkx (by rw [hT]; exact hTa)
  simp only [pureStepInstr, PureRegs.opnd, pureMk2_eq, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, tripRel_setRel h ?_⟩
  rw [hT, hx, hTb, hyb, mk2_fbin_app (Or.inl hax) (by simp) hTu, mk2_fbin_app (Or.inl hay)
    (by rw [hy']; simp) (fun e => hTu (rn_eq_unknown.mp e))]
  obtain ⟨m1, m2, m3, m4, m5⟩ := accKey_other hkd
  unfold KeyRel
  simp only [m1, m2, m3, m4, m5, hkd, if_false, if_true, Bool.false_eq_true, hmd, accExtB]
  exact ⟨rfl, accExtM_step hext hn⟩

/-- Check: an accumulate step onto a chain register. -/
def accStepOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .fbin op mods t d (.reg rx) (.reg ry) =>
      accKeyB (tyCode (.bits t.width), d.idx) && accKeyB (tyCode (.bits t.width), ry.idx) &&
      !mirB d.idx && !mirB ry.idx &&
      plainKeyBM (tyCode (.bits t.width), rx.idx) && !IsAcc (a.get (.bits t.width) rx.idx) &&
      notUnknownB (a.get (.bits t.width) rx.idx) &&
      match a.get (.bits t.width) ry.idx with
      | .app2 g p q => g == .fbin op mods.recorded t &&
          match nextL (chainL g (.app2 g p q)).1 with
          | some T => symTermEq T (a.get (.bits t.width) rx.idx)
          | none => false
      | _ => false
  | _ => false

/-- Check: a left-nested accumulate step onto a chain register. -/
def accStepROK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .fbin op mods t d (.reg ry) (.reg rx) =>
      accKeyB (tyCode (.bits t.width), d.idx) && accKeyB (tyCode (.bits t.width), ry.idx) &&
      mirB d.idx && mirB ry.idx &&
      plainKeyBM (tyCode (.bits t.width), rx.idx) && !IsAcc (a.get (.bits t.width) rx.idx) &&
      notUnknownB (a.get (.bits t.width) rx.idx) &&
      match a.get (.bits t.width) ry.idx with
      | .app2 g p q => g == .fbin op mods.recorded t &&
          match nextL (chainR g (.app2 g p q)).1 with
          | some T => symTermEq T (a.get (.bits t.width) rx.idx)
          | none => false
      | _ => false
  | _ => false

theorem accStepOK_sound {a : PureRegs} {gi : GInstr} (hok : accStepOK a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [accStepOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i op mods t d rx ry hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hy⟩, hmd⟩, hmy⟩, hx⟩, hTa⟩, hTu⟩, hok⟩ := hok
    split at hok
    · rename_i g p q hxy
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨rfl, hok⟩ := hok
      split at hok
      · rename_i T hn
        have hTe := (symTermEq_iff _ _).mp hok
        have hk : LocKind gi.instr := by rw [hi]; trivial
        apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
        intro a' rs has
        rw [hi] at has ⊢
        have hTu' : a.get (.bits t.width) rx.idx ≠ .unknown := by intro e; rw [e] at hTu; cases hTu
        obtain ⟨b', hb', hr⟩ := accStep_stepInstr h hd hy hmd hmy (plainKeyM_of hx) rfl hTa hTu' hxy
          (by rw [hn, hTe]) has
        exact ⟨b', rs, hb', hr⟩
      · cases hok
    · cases hok
  · cases hok

theorem accStepROK_sound {a : PureRegs} {gi : GInstr} (hok : accStepROK a gi = true) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [accStepROK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i op mods t d ry rx hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hy⟩, hmd⟩, hmy⟩, hx⟩, hTa⟩, hTu⟩, hok⟩ := hok
    split at hok
    · rename_i g p q hxy
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨rfl, hok⟩ := hok
      split at hok
      · rename_i T hn
        have hTe := (symTermEq_iff _ _).mp hok
        have hk : LocKind gi.instr := by rw [hi]; trivial
        apply Sol.TcAnyM.iex_sim_ordinary hg hk _ ha
        intro a' rs has
        rw [hi] at has ⊢
        have hTu' : a.get (.bits t.width) rx.idx ≠ .unknown := by intro e; rw [e] at hTu; cases hTu
        obtain ⟨b', hb', hr⟩ := accStepR_stepInstr h hd hy hmd hmy (plainKeyM_of hx) rfl hTa hTu' hxy
          (by rw [hn, hTe]) has
        exact ⟨b', rs, hb', hr⟩
      · cases hok
    · cases hok
  · cases hok

end Sol.TcAnyM
