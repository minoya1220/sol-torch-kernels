import Sol.TcK512.GemmInstrE
import Sol.TcK512.GemmGridDefG

/-! # The edge launch's grid theorem: the checks (see `GemmGridE`)

Choice 0's trace takes every store branch, and its 16 output writes come in four blocks of four,
one block for each store branch (`wb`). Every choice's tail writes only writes of the blocks whose
branch it takes (`wrWalkOK`). Each output write is 32-bit, unguarded, and its address, for each
thread, is `pC + 2 (z M N + row N + col) + r` with `row` and `col` the two sides of its branch's
test and `0 ≤ r ≤ 12` (`wrCert`); each copy's source is `pA + 1024 (z M + row) + r` or
`pB + 1024 (z N + row) + r` with `row` its row test's side and `0 ≤ r ≤ 1008` (`srcCert`). -/

namespace Sol.TcK512.GemmGridE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK512.GemmRunE
open Sol.Tc.Gemm (body flat)
open Sol.TcK512.GemmGridG (shvCase_w pure_w noGStOK noGStOK_ok)
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

set_option maxRecDepth 100000 in
theorem tcCaseS_w {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCaseS TLS defV pr gi = some r) : r.writes = [] := by
  unfold tcCaseS at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldmatrix tr ds a =>
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : TLS.ldm.lookup (gi.site, n) with _ | A <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : TLS.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case cpAsync dA sA size o =>
    rcases o with _ | o
    · simp at h
    simp only at h
    rcases hn : occOf TLS.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    have hnone : TLS.cpa.lookup (gi.site, n) = none := by
      rw [show TLS.cpa = cpaL from rfl, Sol.TcK512.GemmAddrE.cpaL_nil]; rfl
    rw [hnone] at h
    simp only at h
    rcases hA : TLS.cpaS.lookup (gi.site, n) with _ | ⟨Dt, St, Pt⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl

set_option maxRecDepth 100000 in
/-- Global writes only at a global vector store. -/
theorem iex_w {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) : r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  have hng := List.all_eq_true.mp noGStOK_ok gi hm
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi) = some r := hie
  simp only [pathExecTS] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; exact .inl rfl
  · exact .inl (shvCase_w hie')
  · exact .inl (tcCaseS_w hie')
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie'
    have := pure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

/-- The writes a state's step records. -/
def wrOf (s : TSt) : List SymGlobalWrite :=
  match s.cont with
  | .instr gi :: _ => ((iex s.regs gi).map (·.writes)).getD []
  | _ => []

/-- The writes the step `j` places into choice `m`'s tail records. -/
def wrAt (m j : Nat) : List SymGlobalWrite :=
  (((cstepN body iex (decV m) j cEndLE).bind (cdecode body)).map wrOf).getD []

/-- Choice 0's output writes, by store branch. -/
def wb : List (List SymGlobalWrite) := [9, 32, 55, 75].map (wrAt 0)

/-- Two writes, the same. -/
def wEq (w w' : SymGlobalWrite) : Bool :=
  symTermEq w.guard w'.guard && symTermEq w.addr w'.addr && w.width == w'.width && symTermEq w.val w'.val

theorem wEq_eq {w w' : SymGlobalWrite} (h : wEq w w' = true) : w = w' := by
  simp only [wEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases w; cases w'
  simp only at h1 h2 h3 h4
  rw [(symTermEq_iff _ _).mp h1, (symTermEq_iff _ _).mp h2, h3, (symTermEq_iff _ _).mp h4]

/-- A write of a block whose branch choice `m` takes. -/
def wrIn (m : Nat) (w : SymGlobalWrite) : Bool :=
  (List.range 4).any fun b => !((bv m).getD b true) && (wb.getD b []).any (wEq w)

/-- From `c`, each of the next `n + 1` states' writes `wrIn m`. -/
def wrWalk (m : Nat) : Nat → CSt → Bool
  | 0, c => (((cdecode body c).map wrOf).getD []).all (wrIn m)
  | n + 1, c => (((cdecode body c).map wrOf).getD []).all (wrIn m) &&
      match ctstep body iex (decV m) c with
      | some (c', _) => wrWalk m n c'
      | none => true

def wrWalkOK : Bool := (List.range 16).all fun m => wrWalk m (lenV m) cEndLE

/-- A side of a test at least 0. -/
def nonneg (p : Poly) : Bool := decide (0 ≤ (ival Bd p).1)

/-- Within `[lo, hi]`. -/
def within (p : Poly) (lo hi : Int) : Bool := decide (lo ≤ (ival Bd p).1) && decide ((ival Bd p).2 ≤ hi)

/-- An output write's address: `pC + 2 (z M N + row N + col) + r`, `0 ≤ r ≤ 12`, `col` a multiple
of 8, its branch's test `col ≥ N ∨ row ≥ M`. -/
def certC (p X1 Y1 X2 Y2 : Poly) : Bool :=
  Y1 == nP && Y2 == mP && allDvd 8 X1 && nonneg X1 && nonneg X2 && allDvd 4 p &&
    within (sub p (add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP)) (mul X2 nP)) X1)))) 0 12

/-- Block `b`'s writes for thread `t`. -/
def wrCert (t b : Nat) : Bool :=
  (wb.getD b []).all fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
    match pev (CT t) w.addr, gCmp t (gsE.getD b .unknown) with
    | some p, some ((X1, Y1), (X2, Y2)) => certC p X1 Y1 X2 Y2
    | _, _ => false

/-- A copy's source: `pA + 1024 (z M + row) + r` (`row < M`) or `pB + 1024 (z N + row) + r`
(`row < N`), `0 ≤ r ≤ 1008`. -/
def certAB (S X Y : Poly) : Bool :=
  nonneg X && ((Y == mP && within (sub S (add (scale 16 (atom 4)) (scale 1024 (add (mul (atom 7) mP) X)))) 0 1008) ||
    (Y == nP && within (sub S (add (scale 16 (atom 5)) (scale 1024 (add (mul (atom 7) nP) X)))) 0 1008))

def srcCert (t : Nat) : Bool := Sol.TcK512.GemmInvG.cpaPos.all fun q =>
  match Sol.TcK512.GemmAddrE.cpaCmp t q with
  | some (X, Y) => certAB (Sol.TcK512.GemmAddrE.srcP t q) X Y
  | none => false

/-- The checks for threads `[32 a, 32 a + 32)`. -/
def thOK (a : Nat) : Bool := (List.range' (32 * a) 32).all fun t =>
  ((List.range 4).all fun b => wrCert t b) && srcCert t

end Sol.TcK512.GemmGridE
