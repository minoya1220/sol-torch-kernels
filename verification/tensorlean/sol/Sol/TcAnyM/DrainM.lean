import Sol.TcAnyM.WalkM
import Sol.TcAnyM.StwM
import Sol.TcAnyM.Sim3

/-! # The drain: from trip 2 to the exit, `T0` tiles on the left, `T0 + 3m` on the right

The left run uses the recorded tables with a store table `s` of its own (the `T0` trace's stores) and
decides for `T0` tiles; the right run uses `stwExt m s` and decides for `T0 + 3m` tiles. A checked
left run gives the right run, step for step, under the relation. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

/-- The recorded tables with a store table of one's own. -/
def TLs (s : List (Nat × SymTerm × SymTerm)) : TcCfg := { TL with stw := s }

/-- The executor the kernel runs on the left. -/
def iexL (s : List (Nat × SymTerm × SymTerm)) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL (TLs s) Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps rmG (decS 16) pr (.instr gi)

set_option maxRecDepth 100000 in
theorem iexL_le (M : Nat) (s : List (Nat × SymTerm × SymTerm)) {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : iexL s pr gi = some r) : iexC (TLy M s) pr gi = some r := by
  unfold iexL at h; unfold iexC
  simp only [pathExecT] at h ⊢
  split_ifs at h ⊢
  · exact h
  · rw [shvCase_congr (T := TLs s) (T' := TLy M s) rfl rfl]; exact h
  · exact tcCase_mono (T := TLs s) (T' := TLy M s) rfl (fun k v hv => lookup_genTab_lo (N := 16) (M := M) hv)
        (fun k v hv => lookup_genTab_lo (N := 16) (M := M) hv) (fun k v hv => lookup_genTab_lo (N := 14) (M := M) hv) h
  · exact h

/-! ## The drain's K guards -/

/-- Check: a K guard numbered 1 to `T0 + 1`, on its own register, not negated. -/
def ktGuardDM (T0 : Nat) (a : PureRegs) (g : Guard) : Bool :=
  !g.neg && (g.pred.idx == 45 || g.pred.idx == 43) &&
  match K.kGuard (a.get .pred g.pred.idx) with
  | some e => decide (1 ≤ e.2) && decide (e.2 ≤ T0 + 1)
  | none => false

/-- The K guards decide for `T0` tiles on the left as for `T0 + 3m` on the right. -/
theorem ktGuardDM_sound {T0 : Nat} {a b : PureRegs} {g : Guard} (hok : ktGuardDM T0 a g = true) (h : TripRel m a b)
    (h9 : 9 ≤ T0) (h4 : T0 + 3 * m ≤ 1000) : decS T0 (a.guard g) = decS (T0 + 3 * m) (b.guard g) := by
  simp only [ktGuardDM, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hok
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
    · rw [hi, ← hy, ← cnt_succ, nestN_cnt]
      rw [show SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (cnt (j' + 1 + 3 * m)) (.const 0) = g45 (j' + 1 + 3 * m) from rfl,
        show SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (cnt (j' + 1)) (.const 0) = g45 (j' + 1) from rfl,
        decS_g45 (by omega) (by omega) (by omega), decS_g45 (by omega) (by omega) (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
    · rw [hi, ← hy, show ρL (768 * m) (.param 12 .w32) = .param 12 .w32 from rfl]
      have e : (j' : Int) + 1 + 3 * (m : Int) = ((j' + 1 + 3 * m : Nat) : Int) := by push_cast; ring
      rw [e]
      rw [show SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.const ((j' + 1 + 3 * m : Nat) : Int)) _ = g43 (j' + 1 + 3 * m)
          from rfl, show SymTerm.app2 (.setp .ge ⟨.s, .w32⟩) (.const ((j' + 1 : Nat) : Int)) _ = g43 (j' + 1) from rfl,
        decS_g43 (by omega) (by omega) (by omega) (by omega), decS_g43 (by omega) (by omega) (by omega) (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
  · cases hok

/-- A plain guard decided without the tile count, or a drain K guard. -/
def guardDM (T0 : Nat) (a : PureRegs) (g : Guard) : Bool :=
  (guardOK a g && (decAllG (a.guard g)).isSome) || ktGuardDM T0 a g

theorem decS_of_all {T T' : Nat} {g : SymTerm} (h : (decAllG g).isSome = true) : decS T g = decS T' g := by
  unfold decS
  cases hg : decAllG g with
  | none => rw [hg] at h; cases h
  | some b => rfl

theorem guardDM_sound {T0 : Nat} {a b : PureRegs} {g : Guard} (hok : guardDM T0 a g = true) (h : TripRel m a b)
    (h9 : 9 ≤ T0) (h4 : T0 + 3 * m ≤ 1000) : decS T0 (a.guard g) = decS (T0 + 3 * m) (b.guard g) := by
  simp only [guardDM, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨hk, hs⟩ | hk
  · rw [decS_of_all (T' := T0 + 3 * m) hs]; exact guardOK_soundM hk h
  · exact ktGuardDM_sound hk h h9 h4

/-! ## The drain's instructions -/

/-- The copy-issue test as `kt43OK`, for the drain's larger trip numbers: multiples up to 330. -/
def kt43DOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp cmp t d (.reg r₁) (.reg r₂) =>
      d.idx == 43 && decide (tyCode (.bits t.width) = 3) && r₁.idx == 668 &&
      plainKeyBM (tyCode (.bits t.width), r₂.idx) && !IsAcc (a.get (.bits t.width) r₂.idx) &&
      symTermEq (rn (ρL 768) (a.get (.bits t.width) r₂.idx)) (a.get (.bits t.width) r₂.idx) &&
      match a.get (.bits t.width) r₁.idx, a.get (.bits t.width) r₂.idx with
      | .const z, .app2 g p q => (List.range 331).all fun j =>
          symTermEq (uniP (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q)))
            (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q))
      | _, _ => false
  | _ => false

theorem kt43DOK_sound {a : PureRegs} {gi : GInstr} (hok : kt43DOK a gi = true) (hm : m ≤ 330) {b : PureRegs}
    (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [kt43DOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d r₁ r₂ hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', symTermEq_eq_beq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hd, hty⟩, hr₁⟩, hp⟩, hacc⟩, hfix⟩, hok⟩ := hok
    split at hok
    · rename_i z g p q hz hR
      have hu : ∀ j : Nat, j ≤ 330 → uniP (.app2 (.setp cmp t) (.const (z + 3 * j)) (.app2 g p q)) =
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



/-- Any of the checks, with the left store table `s`. -/
def instrDM (s : List (Nat × SymTerm × SymTerm)) (a : PureRegs) (gi : GInstr) : Bool :=
  (notStw gi && (instrOKM a gi || epiOKM a gi || ldvOKM a gi || kt43DOK a gi)) || stwOKM s a gi

theorem instrDM_sound {s : List (Nat × SymTerm × SymTerm)} {a : PureRegs} {gi : GInstr}
    (hok : instrDM s a gi = true) (hM : Mroom M) (hm : m ≤ Mmax) (hm' : m ≤ 330)
    {b : PureRegs} (h : TripRel m a b) {r : PureExecResult} (ha : iexC (TLy M s) a gi = some r) :
    ∃ r', iexC (TLy M (stwExt m s)) b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [instrDM, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨hn, ((hk | hk) | hk) | hk⟩ | hk
  · rw [iexC_TLy hn] at ha ⊢; exact instrOKM_sound hk hM hm h ha
  · rw [iexC_TLy hn] at ha ⊢; exact epiOKM_sound hk h ha
  · rw [iexC_TLy hn] at ha; rw [iexX_eq] at ha
    rw [iexC_TLy hn, iexX_eq]; exact ldvOKM_sound hk h ha
  · rw [iexC_TLy hn] at ha ⊢; exact kt43DOK_sound hk hm' h ha
  · exact stwOKM_sound hk h ha

/-! ## The drain walk -/

/-- The check at one state. -/
def stepDM (s : List (Nat × SymTerm × SymTerm)) (T0 : Nat) (c : CSt) : Bool :=
  !c.exited && match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => instrDM s c.regs gi
    | some (.ite g _ _) => guardDM T0 c.regs g
    | _ => true
  | [] => true

/-- `n` checked steps for `T0` tiles from `a` reach `b`. -/
def walkDM (s : List (Nat × SymTerm × SymTerm)) (T0 : Nat) : Nat → CSt → CSt → Bool
  | 0, a, b => cstEq a b
  | n + 1, a, b => stepDM s T0 a && match ctstep Sol.Tc.Gemm.body (iexL s) (decS T0) a with
    | some (a', _) => walkDM s T0 n a' b
    | none => false

theorem walkDM_append {s : List (Nat × SymTerm × SymTerm)} {T0 n k : Nat} {a b c : CSt}
    (h1 : walkDM s T0 n a b = true) (h2 : walkDM s T0 k b c = true) : walkDM s T0 (n + k) a c = true := by
  induction n generalizing a with
  | zero => simp only [walkDM] at h1; rw [cstEq_eq h1, Nat.zero_add]; exact h2
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [walkDM, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    refine ⟨h0, ?_⟩
    split at h1
    · exact ih h1
    · cases h1

theorem walkDM_sound {s : List (Nat × SymTerm × SymTerm)} {T0 : Nat} :
    ∀ {n : Nat} {a b : CSt}, walkDM s T0 n a b = true →
      cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) n a = some b ∧
        ∀ k < n, ∀ c, cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) k a = some c → stepDM s T0 c = true
  | 0, a, b, h => by
    simp only [walkDM] at h
    exact ⟨by rw [cstEq_eq h]; rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, a, b, h => by
    simp only [walkDM, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      have hst' := ctstep_mono (fun pr gi r h => iexL_le M s h) hst
      obtain ⟨hN, hW⟩ := walkDM_sound h
      refine ⟨by simp [cstepN, hst', hN], ?_⟩
      intro k hk c hc
      cases k with
      | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
      | succ k =>
        simp only [cstepN, hst'] at hc
        exact hW k (by omega) c hc
    · cases h

/-- A checked drain for `T0` tiles gives the drain for `T0 + 3m`, under the relation. -/
theorem drain_of_walk {s : List (Nat × SymTerm × SymTerm)} {T0 n : Nat} (h9 : 9 ≤ T0) (h4 : T0 + 3 * m ≤ 1000)
    (hM : Mroom M) (hm : m ≤ Mmax) {a e b : CSt} (hw : walkDM s T0 n a e = true) (h : CRel (TripRel m) a b) :
    cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) n a = some e ∧
    ∃ e', cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m s))) (decS (T0 + 3 * m)) n b = some e' ∧
      CRel (TripRel m) e e' := by
  obtain ⟨hN, hW⟩ := walkDM_sound (M := M) hw
  refine ⟨hN, cstepN_simW3 (W := fun c => stepDM s T0 c = true) ?_ ?_ n hW h hN⟩
  · intro f k a b gi r hWc hf hR ha
    simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
    exact instrDM_sound hWc hM hm (by omega) hR ha
  · intro f k a b g s₁ s₂ hWc hf hR
    simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
    exact guardDM_sound hWc hR h9 h4

end Sol.TcAnyM
