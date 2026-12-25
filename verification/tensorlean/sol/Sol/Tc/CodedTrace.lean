import Sol.Tc.TraceSim

/-! # The trace with places in the body (`CSt`, `ctstep`)

`tstep`'s continuation holds statements of the body; to store a state of the trace as a small
literal and compare two of them in the kernel, `CSt` holds each continuation statement as its
place in the body instead (`Frame`): a path to a sub-statement, a loop's test after its body
(`test p`, the statement `ite c (doWhile b c) skip` for the loop at `p`), or `skip`. `ctstep` is
`tstep` on places, and `ctstep_sound` says that it steps as `tstep` does on the statements the
places stand for. `cstepN` iterates it, and `cstepN_add` splits a run into stretches. -/

set_option linter.unusedSectionVars false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-- The sub-statement of `s` at path `p`: `0`/`1` into a sequence, `1`/`2` into an `ite`'s
branches, `0` into a loop's body. -/
def subAt : Stmt → List Nat → Option Stmt
  | s, [] => some s
  | .seq a _, 0 :: p => subAt a p
  | .seq _ b, 1 :: p => subAt b p
  | .ite _ a _, 1 :: p => subAt a p
  | .ite _ _ b, 2 :: p => subAt b p
  | .doWhile b _, 0 :: p => subAt b p
  | _, _ => none

theorem subAt_append : ∀ (s : Stmt) (p q : List Nat), subAt s (p ++ q) = (subAt s p).bind (subAt · q)
  | s, [], q => by simp [subAt]
  | .skip, _ :: _, q => by simp [subAt]
  | .instr _, _ :: _, q => by simp [subAt]
  | .seq a b, 0 :: p, q => by simp only [List.cons_append, subAt]; exact subAt_append a p q
  | .seq a b, 1 :: p, q => by simp only [List.cons_append, subAt]; exact subAt_append b p q
  | .seq a b, (n + 2) :: p, q => by simp [subAt]
  | .ite _ a b, 0 :: p, q => by simp [subAt]
  | .ite _ a b, 1 :: p, q => by simp only [List.cons_append, subAt]; exact subAt_append a p q
  | .ite _ a b, 2 :: p, q => by simp only [List.cons_append, subAt]; exact subAt_append b p q
  | .ite _ a b, (n + 3) :: p, q => by simp [subAt]
  | .doWhile b _, 0 :: p, q => by simp only [List.cons_append, subAt]; exact subAt_append b p q
  | .doWhile b _, (n + 1) :: p, q => by simp [subAt]

theorem subAt_child {B : Stmt} {p : List Nat} {s : Stmt} (h : subAt B p = some s) (i : Nat) :
    subAt B (p ++ [i]) = subAt s [i] := by
  rw [subAt_append, h]; rfl

/-- A continuation statement by its place in the body. -/
inductive Frame where
  | sub (p : List Nat)
  | test (p : List Nat)
  | skip
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The statement a place stands for. -/
def Frame.dec (B : Stmt) : Frame → Option Stmt
  | .sub p => subAt B p
  | .test p => match subAt B p with
    | some (.doWhile b c) => some (.ite c (.doWhile b c) .skip)
    | _ => none
  | .skip => some .skip

/-- A state of the trace with its continuation by places. -/
structure CSt where
  fr : List Frame
  regs : PureRegs
  exited : Bool := false
  deriving Repr

/-- The state a coded state stands for. -/
def cdecode (B : Stmt) (c : CSt) : Option TSt :=
  (c.fr.mapM (Frame.dec B)).map fun l => ⟨l, c.regs, c.exited⟩

/-- `tinstr` with the continuation by places. -/
def ctinstr (iexec : PureRegs → GInstr → Option PureExecResult) (c : CSt) (gi : GInstr) (k : List Frame) :
    Option (CSt × PureExecResult) :=
  match iexec c.regs gi with
  | none => none
  | some r =>
    if r.mayExit then
      (if isRetI gi.instr && gi.guard.isNone && k.isEmpty then some (⟨k, r.regs, true⟩, r) else none)
    else some (⟨k, r.regs, false⟩, r)

/-- One step of the trace, by places. -/
def ctstep (B : Stmt) (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (c : CSt) : Option (CSt × PureExecResult) :=
  if c.exited then none else
  match c.fr with
  | [] => none
  | f :: k =>
    match f, f.dec B with
    | _, none => none
    | _, some .skip => some (⟨k, c.regs, false⟩, nilRes c.regs)
    | .sub p, some (.seq _ _) => some (⟨.sub (p ++ [0]) :: .sub (p ++ [1]) :: k, c.regs, false⟩, nilRes c.regs)
    | .sub p, some (.ite g _ _) =>
      match dec (c.regs.guard g) with
      | some true => some (⟨.sub (p ++ [1]) :: k, c.regs, false⟩, nilRes c.regs)
      | some false => some (⟨.sub (p ++ [2]) :: k, c.regs, false⟩, nilRes c.regs)
      | none => none
    | .test p, some (.ite g _ _) =>
      match dec (c.regs.guard g) with
      | some true => some (⟨.sub p :: k, c.regs, false⟩, nilRes c.regs)
      | some false => some (⟨.skip :: k, c.regs, false⟩, nilRes c.regs)
      | none => none
    | .sub p, some (.doWhile _ _) => some (⟨.sub (p ++ [0]) :: .test p :: k, c.regs, false⟩, nilRes c.regs)
    | _, some (.instr gi) =>
      match gi.instr with
      | .bra _ => none
      | _ => ctinstr iexec c gi k
    | _, some _ => none

section Sound

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}

theorem mapM_cons_some {f : Frame → Option Stmt} {a : Frame} {k : List Frame} {l : List Stmt}
    (h : (a :: k).mapM f = some l) : ∃ s l', f a = some s ∧ k.mapM f = some l' ∧ l = s :: l' := by
  simp only [List.mapM_cons, Option.bind_eq_bind] at h
  cases ha : f a with
  | none => simp [ha] at h
  | some s =>
    cases hk : k.mapM f with
    | none => simp [ha, hk] at h
    | some l' => simp [ha, hk] at h; exact ⟨s, l', rfl, rfl, h.symm⟩

theorem mapM_cons_of {f : Frame → Option Stmt} {a : Frame} {k : List Frame} {s : Stmt} {l' : List Stmt}
    (ha : f a = some s) (hk : k.mapM f = some l') : (a :: k).mapM f = some (s :: l') := by
  simp [List.mapM_cons, ha, hk]

theorem mapM_isEmpty {f : Frame → Option Stmt} {k : List Frame} {l : List Stmt} (h : k.mapM f = some l) :
    k.isEmpty = l.isEmpty := by
  cases k with
  | nil => simp at h; subst h; rfl
  | cons a k => obtain ⟨_, _, _, _, rfl⟩ := mapM_cons_some h; rfl

theorem ctinstr_sound {f0 : List Frame} {c0 : List Stmt} {regs : PureRegs} {gi : GInstr} {k : List Frame} {l' : List Stmt}
    (hk : k.mapM (Frame.dec B) = some l') :
    (ctinstr iexec ⟨f0, regs, false⟩ gi k).map (fun p => (cdecode B p.1, p.2)) =
      (tinstr iexec ⟨c0, regs, false⟩ gi l').map (fun p => (some p.1, p.2)) := by
  have he := mapM_isEmpty hk
  unfold ctinstr tinstr
  simp only
  cases iexec regs gi with
  | none => rfl
  | some r =>
    simp only
    by_cases hm : r.mayExit = true
    · simp only [hm, if_true, he]
      split <;> simp [cdecode, hk]
    · simp [hm, cdecode, hk]

/-- `ctstep` steps as `tstep` does on the decoded state, and stops when it stops. -/
theorem ctstep_sound {c : CSt} {s : TSt} (hd : cdecode B c = some s) :
    (ctstep B iexec dec c).map (fun p => (cdecode B p.1, p.2)) =
      (tstep iexec dec s).map (fun p => (some p.1, p.2)) := by
  obtain ⟨fr, regs, ex⟩ := c
  simp only [cdecode, Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  cases ex
  case true => simp [ctstep, tstep]
  case false =>
  cases fr with
  | nil => simp at hl; subst hl; simp [ctstep, tstep]
  | cons f k =>
    obtain ⟨st, l', hst, hk, rfl⟩ := mapM_cons_some hl
    cases f with
    | sub p =>
      simp only [Frame.dec] at hst
      cases st with
      | skip => simp [ctstep, tstep, Frame.dec, hst, cdecode, hk]
      | seq a b =>
        have h0 := subAt_child hst 0; have h1 := subAt_child hst 1
        simp only [subAt] at h0 h1
        simp [ctstep, tstep, Frame.dec, hst, cdecode, List.mapM_cons, h0, h1, hk]
      | ite g a b =>
        have h1 := subAt_child hst 1; have h2 := subAt_child hst 2
        simp only [subAt] at h1 h2
        cases hdg : dec (regs.guard g) with
        | none => simp [ctstep, tstep, Frame.dec, hst, hdg]
        | some bb =>
          cases bb <;> simp [ctstep, tstep, Frame.dec, hst, hdg, cdecode, List.mapM_cons, h1, h2, hk]
      | doWhile b g =>
        have h0 := subAt_child hst 0
        simp only [subAt] at h0
        simp [ctstep, tstep, Frame.dec, hst, cdecode, List.mapM_cons, h0, hk]
      | instr gi =>
        cases hgi : gi.instr with
        | bra t => simp [ctstep, tstep, Frame.dec, hst, hgi]
        | _ =>
          simp only [ctstep, tstep, Frame.dec, hst, hgi, Bool.false_eq_true, if_false]
          exact ctinstr_sound hk
    | test p =>
      simp only [Frame.dec] at hst
      cases hp : subAt B p with
      | none => simp [hp] at hst
      | some st0 =>
        cases st0 with
        | doWhile b g =>
          simp only [hp, Option.some.injEq] at hst
          subst hst
          cases hdg : dec (regs.guard g) with
          | none => simp [ctstep, tstep, Frame.dec, hp, hdg]
          | some bb =>
            cases bb <;> simp [ctstep, tstep, Frame.dec, hp, hdg, cdecode, List.mapM_cons, hk]
        | _ => simp [hp] at hst
    | skip =>
      simp only [Frame.dec, Option.some.injEq] at hst
      subst hst
      simp [ctstep, tstep, Frame.dec, cdecode, hk]

end Sound

/-- `n` steps by places from `c` (`none` if the trace stops sooner). -/
def cstepN (B : Stmt) (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool) :
    Nat → CSt → Option CSt
  | 0, c => some c
  | n + 1, c => match ctstep B iexec dec c with
    | some (c', _) => cstepN B iexec dec n c'
    | none => none

section Steps

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}

theorem cstepN_add : ∀ (a b : Nat) (c : CSt),
    cstepN B iexec dec (a + b) c = (cstepN B iexec dec a c).bind (cstepN B iexec dec b)
  | 0, b, c => by simp [cstepN]
  | a + 1, b, c => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [cstepN]
    cases ctstep B iexec dec c with
    | none => rfl
    | some p => exact cstepN_add a b p.1

theorem cstepN_one (c : CSt) : cstepN B iexec dec 1 c = (ctstep B iexec dec c).map (·.1) := by
  simp only [cstepN]; cases ctstep B iexec dec c <;> rfl

theorem cstepN_succ (n : Nat) (c : CSt) :
    cstepN B iexec dec (n + 1) c = (cstepN B iexec dec n c).bind fun c => (ctstep B iexec dec c).map (·.1) := by
  rw [cstepN_add]; congr 1; funext c'; exact cstepN_one c'

theorem cstepN_none {c : CSt} (h : ctstep B iexec dec c = none) : ∀ n, cstepN B iexec dec (n + 1) c = none := by
  intro n; simp [cstepN, h]

end Steps

/-- Equality of register files, by `symTermEq`. -/
def entriesEq : List (RegKey × SymTerm) → List (RegKey × SymTerm) → Bool
  | [], [] => true
  | (k, t) :: l, (k', t') :: l' => k == k' && symTermEq t t' && entriesEq l l'
  | _, _ => false

theorem entriesEq_eq : ∀ {l l' : List (RegKey × SymTerm)}, entriesEq l l' = true → l = l'
  | [], [], _ => rfl
  | (k, t) :: l, (k', t') :: l', h => by
    simp only [entriesEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ht⟩, hl⟩ := h
    rw [(symTermEq_iff t t').1 ht, entriesEq_eq hl]
  | [], _ :: _, h => by simp [entriesEq] at h
  | _ :: _, [], h => by simp [entriesEq] at h

/-- Equality of coded states, checkable in the kernel. -/
def cstEq (a b : CSt) : Bool :=
  decide (a.fr = b.fr) && entriesEq a.regs.entries b.regs.entries && symTermEq a.regs.base b.regs.base &&
    a.exited == b.exited

theorem cstEq_eq {a b : CSt} (h : cstEq a b = true) : a = b := by
  obtain ⟨fa, ⟨ea, ba⟩, xa⟩ := a
  obtain ⟨fb, ⟨eb, bb⟩, xb⟩ := b
  simp only [cstEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, he⟩, hb⟩, rfl⟩ := h
  rw [entriesEq_eq he, (symTermEq_iff _ _).1 hb]

/-- The check of one stretch: `n` steps from `a` reach `b`. -/
def stretchOK (B : Stmt) (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (n : Nat) (a b : CSt) : Bool :=
  match cstepN B iexec dec n a with
  | some c => cstEq c b
  | none => false

theorem stretchOK_eq {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    {n : Nat} {a b : CSt} (h : stretchOK B iexec dec n a b = true) : cstepN B iexec dec n a = some b := by
  unfold stretchOK at h
  split at h
  · next c hc => rw [hc, cstEq_eq h]
  · cases h

/-- The trace as `TraceSim` takes it: the states the coded run from `c0` stands for. -/
def codedS (B : Stmt) (iexec : PureRegs → GInstr → Option PureExecResult) (dec : SymTerm → Option Bool)
    (c0 : CSt) (k : Nat) : Option TSt :=
  (cstepN B iexec dec k c0).bind (cdecode B)

section Facts

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {c0 cN : CSt} {N : Nat}

theorem codedS_some {k : Nat} {s : TSt} (h : codedS B iexec dec c0 k = some s) :
    ∃ c, cstepN B iexec dec k c0 = some c ∧ cdecode B c = some s := by
  unfold codedS at h
  cases hc : cstepN B iexec dec k c0 with
  | none => simp [hc] at h
  | some c => exact ⟨c, rfl, by simpa [hc] using h⟩

theorem ctstep_none_iff {c : CSt} {s : TSt} (hd : cdecode B c = some s) :
    ctstep B iexec dec c = none ↔ tstep iexec dec s = none := by
  have := ctstep_sound (iexec := iexec) (dec := dec) hd
  constructor
  · intro h; rw [h] at this; simpa using this.symm
  · intro h; rw [h] at this; simpa using this

theorem codedS_next : ∀ k s s' r, codedS B iexec dec c0 k = some s → tstep iexec dec s = some (s', r) →
    codedS B iexec dec c0 (k + 1) = some s' := by
  intro k s s' r hS ht
  obtain ⟨c, hc, hd⟩ := codedS_some hS
  have hs := ctstep_sound (iexec := iexec) (dec := dec) hd
  rw [ht] at hs
  cases hct : ctstep B iexec dec c with
  | none => rw [hct] at hs; cases hs
  | some p =>
    rw [hct] at hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    unfold codedS
    rw [cstepN_succ, hc]
    simp [hct, hs.1]

variable (hN : cstepN B iexec dec N c0 = some cN) (hend : cN.fr = [])
include hN hend

theorem codedS_stop {k : Nat} {s : TSt} (hS : codedS B iexec dec c0 k = some s) (ht : tstep iexec dec s = none) :
    k = N ∧ s.cont = [] := by
  obtain ⟨c, hc, hd⟩ := codedS_some hS
  have hct := (ctstep_none_iff hd).2 ht
  rcases Nat.lt_trichotomy k N with hlt | rfl | hgt
  · obtain ⟨j, rfl⟩ : ∃ j, N = k + (j + 1) := ⟨N - k - 1, by omega⟩
    rw [cstepN_add, hc] at hN
    simp only [Option.bind_some] at hN
    rw [cstepN_none hct] at hN; cases hN
  · refine ⟨rfl, ?_⟩
    rw [hN] at hc; cases hc
    simp only [cdecode, hend, List.mapM_nil] at hd
    change some _ = some s at hd
    cases hd; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = N + (j + 1) := ⟨k - N - 1, by omega⟩
    rw [cstepN_add, hN] at hc
    simp only [Option.bind_some] at hc
    have hnone : ctstep B iexec dec cN = none := by simp [ctstep, hend]
    rw [cstepN_none hnone] at hc; cases hc

theorem codedS_end : ∀ k s, codedS B iexec dec c0 k = some s → tstep iexec dec s = none →
    s.cont = [] ∨ s.exited = true :=
  fun _ _ hS ht => Or.inl (codedS_stop hN hend hS ht).2

theorem codedS_after : ∀ k s, codedS B iexec dec c0 k = some s → tstep iexec dec s = none →
    ∀ k', k < k' → codedS B iexec dec c0 k' = none := by
  intro k s hS ht k' hk
  obtain ⟨c, hc, hd⟩ := codedS_some hS
  have hct := (ctstep_none_iff hd).2 ht
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + (j + 1) := ⟨k' - k - 1, by omega⟩
  unfold codedS
  rw [cstepN_add, hc]
  simp [cstepN_none hct]

theorem codedS_exc : ∀ k s, codedS B iexec dec c0 k = some s → s.exited = true → s.cont = [] := by
  intro k s hS hx
  exact (codedS_stop hN hend hS (by simp [tstep, hx])).2

end Facts

/-! ## A table of the trace's steps

`stretchTabOK` checks a stretch as `stretchOK` does and also that each state on the way has the
recorded `info` (what the kernel's invariant needs to know of a place: its instruction's site and
its occurrence, say). -/

/-- `n` steps from `a` reach `b`, and the `k`-th state on the way has `info` the `k`-th entry of
`tab`. -/
def stretchTabOK {α : Type} [DecidableEq α] (B : Stmt) (iexec : PureRegs → GInstr → Option PureExecResult)
    (dec : SymTerm → Option Bool) (info : CSt → α) : Nat → CSt → CSt → List α → Bool
  | 0, a, b, tab => cstEq a b && tab.isEmpty
  | n + 1, a, b, tab => match tab, ctstep B iexec dec a with
    | x :: tab', some (a', _) => decide (info a = x) && stretchTabOK B iexec dec info n a' b tab'
    | _, _ => false

theorem stretchTabOK_eq {α : Type} [DecidableEq α] {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult}
    {dec : SymTerm → Option Bool} {info : CSt → α} :
    ∀ {n : Nat} {a b : CSt} {tab : List α}, stretchTabOK B iexec dec info n a b tab = true →
      cstepN B iexec dec n a = some b ∧ tab.length = n ∧
      ∀ k, k < n → ∃ c, cstepN B iexec dec k a = some c ∧ tab[k]? = some (info c)
  | 0, a, b, tab, h => by
    simp only [stretchTabOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [cstEq_eq h1]; rfl, by simpa using h2, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, a, b, tab, h => by
    unfold stretchTabOK at h
    split at h
    · next x tab' a' r hct =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hx, hrest⟩ := h
      obtain ⟨hN, hlen, hk⟩ := stretchTabOK_eq hrest
      refine ⟨by simp [cstepN, hct, hN], by simp [hlen], fun k hkn => ?_⟩
      cases k with
      | zero => exact ⟨a, rfl, by simp [hx]⟩
      | succ k =>
        obtain ⟨c, hc, hck⟩ := hk k (by omega)
        exact ⟨c, by simp [cstepN, hct, hc], by simpa using hck⟩
    · cases h

end Sol.Tc.SymTc
