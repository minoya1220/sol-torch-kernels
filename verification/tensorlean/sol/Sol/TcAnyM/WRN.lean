import Sol.TcAnyM.EpiWT
import Sol.TcAnyM.FragT

/-! # The drain's roundings: every output write converts to bf16 to nearest, every stored chain
adds in f32 to nearest (no modifiers), checked by one walk per `T0` (`WR/`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- A load-element `cvt` with no modifiers. -/
def ldRn : SymTerm → Bool
  | .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue _ 2 _)) => md == {}
  | _ => false

/-- An output value: a pack of two such `cvt`s. -/
def valRn : SymTerm → Bool
  | .app2 (.pack .b32) a b => ldRn a && ldRn b
  | _ => false

def stvR (T0 : Nat) (c : CSt) : Bool :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => match gi.instr with
      | .stv .global .. => match iexL (stwOf T0) c.regs gi with
        | some r => r.writes.all fun w => valRn w.val
        | none => false
      | _ => true
    | _ => true
  | [] => true

def walkR (T0 : Nat) : Nat → CSt → Bool
  | 0, _ => true
  | n + 1, c => stvR T0 c && match ctstep Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) c with
    | some (c', _) => walkR T0 n c'
    | none => true

theorem walkR_sound {T0 : Nat} :
    ∀ {n : Nat} {c : CSt}, walkR T0 n c = true → ∀ j < n, ∀ c',
      cstepN Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) j c = some c' → stvR T0 c' = true
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, c, h, j, hj, c', hc => by
    simp only [walkR, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
    | succ j =>
      simp only [cstepN] at hc
      split at h1
      · rename_i c2 r hst
        rw [hst] at hc
        exact walkR_sound h1 j (by omega) c' hc
      · rename_i hst
        rw [hst] at hc; cases hc

/-- Every stored chain adds with no modifiers. -/
def addRnB (stw : List (Nat × SymTerm × SymTerm)) : Bool :=
  stw.all fun e => match readV e.2.2 with
    | some (_, p1, p2) => p1.f == .fbin .add {} .f32 && p2.f == .fbin .add {} .f32
    | none => false

theorem ldRn_eq {t : SymTerm} (h : ldRn t = true) :
    ∃ s m', t = .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m')) := by
  unfold ldRn at h
  split at h
  · rename_i md s m'
    simp only [beq_iff_eq] at h
    subst h; exact ⟨s, m', rfl⟩
  · cases h

theorem valRn_eq {v : SymTerm} (h : valRn v = true) :
    ∃ a b, v = .app2 (.pack .b32) a b ∧ ldRn a = true ∧ ldRn b = true := by
  unfold valRn at h
  split at h
  · rename_i a b
    simp only [Bool.and_eq_true] at h
    exact ⟨a, b, rfl, h.1, h.2⟩
  · cases h

theorem addRn_of {stw : List (Nat × SymTerm × SymTerm)} (h : addRnB stw = true) {site : Nat} {A V0 : SymTerm}
    (hl : stw.lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP} (hr : readV V0 = some (q, p1, p2)) :
    p1.f = .fbin .add {} .f32 ∧ p2.f = .fbin .add {} .f32 := by
  have hm := lookup_memQ hl
  have := List.all_eq_true.mp h _ hm
  simp only [hr, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- Every stored chain's A and B rows lie in the tile, at every thread. -/
def rowOK (p : CP) (o : Nat) : Bool :=
  decide (RAs (p.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p.j).1 < 64) &&
  decide (RBs (p.g.headD 0) (o / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o % 32) p.j).2 < 64)

def rowsB (stw : List (Nat × SymTerm × SymTerm)) : Bool :=
  stw.all fun e => match readV e.2.2 with
    | some (_, p1, p2) => (List.range 128).all fun o => rowOK p1 o && rowOK p2 o
    | none => false

theorem rows_of {stw : List (Nat × SymTerm × SymTerm)} (h : rowsB stw = true) {site : Nat} {A V0 : SymTerm}
    (hl : stw.lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP} (hr : readV V0 = some (q, p1, p2))
    {o : Nat} (ho : o < 128) :
    (RAs (p1.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p1.j).1 < 64 ∧
      RBs (p1.g.headD 0) (o / 32) + 8 * boS (p1.g.headD 0) + (MmaShape.cAt (o % 32) p1.j).2 < 64) ∧
    (RAs (p2.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p2.j).1 < 64 ∧
      RBs (p2.g.headD 0) (o / 32) + 8 * boS (p2.g.headD 0) + (MmaShape.cAt (o % 32) p2.j).2 < 64) := by
  have hm := lookup_memQ hl
  have := List.all_eq_true.mp h _ hm
  simp only [hr, List.all_eq_true, List.mem_range, Bool.and_eq_true, rowOK, decide_eq_true_eq] at this
  exact this o ho

end Sol.TcAnyM.ThreadM
