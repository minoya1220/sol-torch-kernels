import Sol.TcAnyM.StvPT

/-! # The output writes for `T` tiles: 32-bit, unguarded, inside C

Global writes come only from the four output stores (`iex_wT`). Their writes are the `T0` drain's (the
trip relation fixes the stores' terms), checked from each drain's last checkpoint in quarters of the
block (`walkW`): 32-bit, unguarded, each address a polynomial in C. -/

namespace Sol.TcAnyM
open Sol.Tc.Gemm (body flat)
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal

theorem GtcCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCase T defV pr gi = some r) : r.writes = [] := by
  unfold tcCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldmatrix tr ds a =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.ldm.lookup (gi.site, n) with _ | A <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case cpAsync dA sA size o =>
    rcases o with _ | o
    · simp at h
    simp only at h
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.cpa.lookup (gi.site, n) with _ | ⟨Dt, St, z⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h
    rfl

theorem GshvCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shvCase T defV pr gi = some r) : r.writes = [] := by
  unfold shvCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldv sp t w ds a =>
    cases sp <;> cases w <;> simp only at h <;> try (cases h; done)
    rcases hA : T.ldv.lookup gi.site with _ | A <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; rfl
  case st sp t w a v =>
    cases sp <;> simp only at h <;> try (cases h; done)
    rcases hA : T.stw.lookup gi.site with _ | ⟨A, V⟩ <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; rfl

theorem GshCase_w {D : ExecCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shCase D defV pr gi = some r) : r.writes = [] := by
  unfold shCase at h
  split at h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · cases h; rfl
  · cases h


theorem Gpure_w {D : ExecCfg} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : pureExecStmtD D Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps pr (.instr gi) = some r)
    (h1 : ∀ t w a v, gi.instr ≠ .st .global t w a v) :
    r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  simp only [pureExecStmtD] at h
  split at h
  · cases h; rename_i hs; exact .inl (GshCase_w hs)
  split at h
  all_goals (repeat' (first | split at h | split_ifs at h))
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact absurd ‹_› (h1 _ _ _ _))
    | (exact .inr ⟨_, _, _, _, by assumption⟩)

/-- The body stores nothing to global memory but by `st.global.v`. -/
def noGStOK : Bool := (flat body).all fun g => match g.instr with
  | .st .global .. => false | _ => true

theorem GnoGStOK_ok : noGStOK = true := by decide +kernel

/-- Thread `t`'s write address polynomial: 4-aligned, in the C tensor `[pC, pC + 2 M N Z)`. -/
def inCT (p : Sol.Tc.Poly.Poly) : Bool :=
  allDvd 4 p && decide (0 ≤ (ival Bd (sub p (scale 16 (atom 6)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 6)) (scale 8192 (mul (mul mP nP) zP))) (add p (const 4)))).1)

/-- Writes of threads `[32 q, 32 q + 32)`: 32-bit, unguarded, addresses in C. -/
def wrCheckT (q : Nat) (ws : List SymGlobalWrite) : Bool :=
  ws.all fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
    (List.range' (32 * q) 32).all fun t => match pev (CT t) w.addr with
      | some p => inCT p
      | none => false

def stvWOK (s : List (Nat × SymTerm × SymTerm)) (q : Nat) (c : CSt) : Bool :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => match gi.instr with
      | .stv .global .. => match iexL s c.regs gi with
        | some r => wrCheckT q r.writes
        | none => false
      | _ => true
    | _ => true
  | [] => true

def walkW (s : List (Nat × SymTerm × SymTerm)) (T0 q : Nat) : Nat → CSt → Bool
  | 0, _ => true
  | n + 1, a => stvWOK s q a && match ctstep Sol.Tc.Gemm.body (iexL s) (decS T0) a with
    | some (a', _) => walkW s T0 q n a'
    | none => true

theorem walkW_sound {s : List (Nat × SymTerm × SymTerm)} {T0 q : Nat} :
    ∀ {n : Nat} {a : CSt}, walkW s T0 q n a = true → ∀ j < n, ∀ c,
      cstepN Sol.Tc.Gemm.body (iexL s) (decS T0) j a = some c → stvWOK s q c = true
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, a, h, j, hj, c, hc => by
    simp only [walkW, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
    | succ j =>
      simp only [cstepN] at hc
      split at h1
      · rename_i a' r hst
        rw [hst] at hc
        exact walkW_sound h1 j (by omega) c hc
      · rename_i hst
        rw [hst] at hc; cases hc

end Sol.TcAnyM
