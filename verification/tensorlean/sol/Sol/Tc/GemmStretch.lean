import Sol.Tc.Lit
import Sol.Tc.CodedTrace
import Mathlib.Tactic.IntervalCases

/-! # One checked stretch of a trace

`trace_stretch dec cEnd j n` proves `stretch_j`: `n` steps of the trace from the recorded state `ck j` reach the next
one (`cEnd` after the last stretch), with the table `tab j`. The kernel runs the stretch 50 steps at a
time, from recorded states, so that a check needs about 7 GB of memory and not 13. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

namespace Sol.Tc

/-- Two checked stretches, one after the other, make one. -/
theorem stretchTabOK_append {α : Type} [DecidableEq α] {B : Stmt}
    {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool} {info : CSt → α}
    {m : Nat} {c : CSt} {t' : List α} :
    ∀ {n : Nat} {a b : CSt} {t : List α}, stretchTabOK B iexec dec info n a b t = true →
      stretchTabOK B iexec dec info m b c t' = true → stretchTabOK B iexec dec info (n + m) a c (t ++ t') = true
  | 0, a, b, t, h1, h2 => by
    simp only [stretchTabOK, Bool.and_eq_true, List.isEmpty_iff] at h1
    obtain ⟨h1, rfl⟩ := h1
    rw [cstEq_eq h1, Nat.zero_add, List.nil_append]; exact h2
  | n + 1, a, b, t, h1, h2 => by
    rw [Nat.succ_add]
    unfold stretchTabOK at h1 ⊢
    split at h1
    · next x tab' a' r hct =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hx, hrest⟩ := h1
      simp only [List.cons_append, hct, hx, decide_true, Bool.true_and]
      exact stretchTabOK_append hrest h2
    · cases h1

/-- The states a stretch from `a` is cut at: `a`, then the recorded ones. -/
def cutAt (a : CSt) (l : List CSt) (i : Nat) : CSt := if i = 0 then a else l.getD (i - 1) a

/-- A stretch from its runs of `s` steps, `p` of them, and the rest. -/
theorem stretch_cut {α : Type} [DecidableEq α] {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult}
    {dec : SymTerm → Option Bool} {info : CSt → α} (s : Nat) (l : List CSt) {a c : CSt} {t : List α} :
    ∀ (p : Nat) {n : Nat}, s * p ≤ n →
      (∀ i < p, stretchTabOK B iexec dec info s (cutAt a l i) (cutAt a l (i + 1)) ((t.drop (s * i)).take s) = true) →
      stretchTabOK B iexec dec info (n - s * p) (cutAt a l p) c (t.drop (s * p)) = true →
      stretchTabOK B iexec dec info n a c t = true
  | 0, _, _, _, h => by simpa [cutAt] using h
  | p + 1, n, hn, h, hl => stretch_cut s l p (by rw [Nat.mul_succ] at hn; omega) (fun i hi => h i (by omega)) (by
      have := stretchTabOK_append (h p (by omega)) (by rwa [Nat.mul_succ, ← List.drop_drop] at hl)
      rwa [List.take_append_drop, show s + (n - (s * p + s)) = n - s * p by rw [Nat.mul_succ] at hn; omega] at this)

open Lean in
macro "trace_stretch " dec:ident e:term:max j:num n:num : command => do
  let ns ← Macro.getCurrNamespace
  let s := if j.getNat < 10 then s!"0{j.getNat}" else s!"{j.getNat}"
  let id (x : String) := mkIdent (Name.mkSimple x)
  let p := Syntax.mkNumLit (toString ((n.getNat - 1) / 50))
  `(set_option maxHeartbeats 0
    set_option maxRecDepth 100000
    #lit $(mkIdent (ns ++ Name.mkSimple s!"cut_{s}")) : List CSt := (List.range $p).map fun i =>
      (cstepN Gemm.body $(id "iex") $dec (50 * (i + 1)) ($(id "ck") $j)).getD $(id "cs0")
    theorem $(id s!"stretch_{s}") : stretchTabOK Gemm.body $(id "iex") $dec $(id "ginfo") $n ($(id "ck") $j) $e
        ($(id "tab") $j) = true :=
      stretch_cut 50 $(id s!"cut_{s}") $p (by decide) (by intro i hi; interval_cases i <;> decide +kernel)
        (by decide +kernel))

end Sol.Tc
