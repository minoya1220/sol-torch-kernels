import Sol.TcK192.GemmInstrG

/-! # The GEMM launch's grid theorem: the checks (see `GemmGridG`)

The output writes' check (`wrOK`) and the copy sources' check (`srcRangeOK`), by quarters of the
block so that each kernel check fits in memory. -/

namespace Sol.TcK192.GemmGridG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK192.GemmRunG
open Sol.Tc.Gemm (body flat)

theorem tcCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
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

theorem shvCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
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

theorem shCase_w {D : ExecCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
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


theorem pure_w {D : ExecCfg} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : pureExecStmtD D block ps pr (.instr gi) = some r)
    (h1 : ∀ t w a v, gi.instr ≠ .st .global t w a v) :
    r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  simp only [pureExecStmtD] at h
  split at h
  · cases h; rename_i hs; exact .inl (shCase_w hs)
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

theorem noGStOK_ok : noGStOK = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Global writes only at a global vector store. -/
theorem iex_w {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) : r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  have hng := List.all_eq_true.mp noGStOK_ok gi hm
  have hie' : pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi) = some r := hie
  simp only [pathExecT] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; exact .inl rfl
  · exact .inl (shvCase_w hie')
  · exact .inl (tcCase_w hie')
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie'
    have := pure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

open Sol.TcK192.GemmPosG Sol.TcK192.GemmFootG Sol.TcK192.GemmAddrG Sol.TcK192.GemmInvG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert

/-- The writes the step at `2600 + m` records. -/
def wrList (m : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN body iex decAllG m (ck 13) with
  | some c => match cdecode body c with
    | some s => match s.cont with
      | .instr gi :: _ => (iex s.regs gi).map (·.writes)
      | _ => none
    | none => none
  | none => none

/-- Thread `t`'s write address polynomial: 4-aligned, in the C tensor `[pC, pC + 2 M N)`. -/
def inC (p : Sol.Tc.Poly.Poly) : Bool :=
  allDvd 4 p && decide (0 ≤ (ival Bd (sub p (scale 16 (atom 6)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 6)) (scale 8192 (mul (mul mP nP) zP))) (add p (const 4)))).1)

/-- The output writes: 16 per thread, 32-bit, unguarded, each address of threads `[32 a, 32 a + 32)` a
polynomial in C. -/
def wrCheck (a : Nat) (ws : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  ws.length == 16 && ws.all (fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
      (List.range' (32 * a) 32).all fun t => match pev (CT t) w.addr with
        | some p => inC p
        | none => false)

/-- `wrCheck` for threads `[32 a, 32 a + 32)`, run in `GemmGridP0G` to `GemmGridP3G`. -/
def wrOK (a : Nat) : Bool :=
  match wrList 30, wrList 53, wrList 76, wrList 96 with
  | some l1, some l2, some l3, some l4 => wrCheck a (l1 ++ l2 ++ l3 ++ l4)
  | _, _, _, _ => false

/-- A copy source polynomial in the A tensor `[pA, pA + 2 M K)` or the B tensor `[pB, pB + 2 N K)`. -/
def inAB (p : Sol.Tc.Poly.Poly) : Bool :=
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 4)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 4)) (scale 24576 (mul mP zP))) (add p (const 16)))).1)) ||
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 5)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 5)) (scale 24576 (mul nP zP))) (add p (const 16)))).1))

/-- The copy sources of threads `[32 a, 32 a + 32)` in A or B. -/
def srcRangeOK (a : Nat) : Bool := (List.range' (32 * a) 32).all fun t => cpaPos.all fun q => inAB (srcP t q)

end Sol.TcK192.GemmGridG
