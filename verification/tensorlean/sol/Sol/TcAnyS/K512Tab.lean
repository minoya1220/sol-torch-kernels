import Sol.TcAnyS.KS
import Sol.TcKS.GemmLitG

/-! # The K = 512 tensor-core tables repeat every three trips

Checked by the kernel: each `ldmatrix` and `mma.sync` entry of trips 1 to 4 equals, after the loop
renaming by 768 places, the entry three trips on. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.TcKS.GemmRunG

/-- The `ldmatrix` table check. -/
def ldmPerOK : Bool :=
  TL.ldm.all fun e => !(1 ≤ e.1.2 && e.1.2 + 3 < 16) ||
    match TL.ldm.lookup (e.1.1, e.1.2 + 3) with
    | some A' => symTermEq (rn (ρL 768) e.2) A'
    | none => false

set_option maxRecDepth 100000 in
theorem ldmPerOK_true : ldmPerOK = true := by decide

/-- Lists equal after renaming, term by term. -/
def listRnEq (xs ys : List SymTerm) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun p => symTermEq (rn (ρL 768) p.1) p.2

/-- The `mma.sync` table check. -/
def mmaPerOK : Bool :=
  TL.mma.all fun e => !(1 ≤ e.1.2 && e.1.2 + 3 < 16) ||
    match TL.mma.lookup (e.1.1, e.1.2 + 3) with
    | some (As, Bs, Cs) => listRnEq e.2.1 As && listRnEq e.2.2.1 Bs && listRnEq e.2.2.2 Cs
    | none => false

set_option maxRecDepth 100000 in
theorem mmaPerOK_true : mmaPerOK = true := by decide

theorem listRnEq_eq {xs ys : List SymTerm} (h : listRnEq xs ys = true) : ys = xs.map (rn (ρL 768)) := by
  unfold listRnEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, hall⟩ := h
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, symTermEq_eq_beq, beq_iff_eq] at hall
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hall.1.symm, ih (by simpa using hl) (fun p hp => by simpa [symTermEq_eq_beq] using hall.2 p hp)⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    rcases e with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : k == k'
    · simp only [hk] at h; simp only [Option.some.injEq] at h
      have := beq_iff_eq.mp hk; subst this; subst h; simp
    · simp only [hk] at h; exact List.mem_cons_of_mem _ (ih h)

theorem ldm_per {site n : Nat} (h1 : 1 ≤ n) (h2 : n + 3 < 16) {A : SymTerm}
    (hA : TL.ldm.lookup (site, n) = some A) : TL.ldm.lookup (site, n + 3) = some (rn (ρL (256 * 3)) A) := by
  have hm := lookup_mem hA
  have := List.all_eq_true.mp ldmPerOK_true _ hm
  simp only [h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i A' hA'
    rw [hA']; simp only [symTermEq_eq_beq, beq_iff_eq] at this; rw [this]
  · cases this

theorem mma_per {site n : Nat} (h1 : 1 ≤ n) (h2 : n + 3 < 16) {As Bs Cs : List SymTerm}
    (hA : TL.mma.lookup (site, n) = some (As, Bs, Cs)) :
    TL.mma.lookup (site, n + 3) = some (As.map (rn (ρL (256 * 3))), Bs.map (rn (ρL (256 * 3))),
      Cs.map (rn (ρL (256 * 3)))) := by
  have hm := lookup_mem hA
  have := List.all_eq_true.mp mmaPerOK_true _ hm
  simp only [h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i As' Bs' Cs' hA'
    rw [hA']
    simp only [Bool.and_eq_true] at this
    rw [listRnEq_eq this.1.1, listRnEq_eq this.1.2, listRnEq_eq this.2]
  · cases this

/-- The copy source three trips on: the base renamed, the constant `384` on. -/
def shiftS : SymTerm → Option SymTerm
  | .app2 (.ibin .add t) X (.const c) => some (.app2 (.ibin .add t) (rn (ρL 768) X) (.const (c + 384)))
  | _ => none

/-- The `cp.async` table check (copies run in trips 0 to 5). -/
def cpaPerOK : Bool :=
  TL.cpa.all fun e => !(1 ≤ e.1.2 && e.1.2 + 3 < 14) ||
    match TL.cpa.lookup (e.1.1, e.1.2 + 3) with
    | some (D', S', z') => symTermEq (rn (ρL 768) e.2.1) D' && (shiftS e.2.2.1).any (symTermEq · S') && z' == e.2.2.2
    | none => false

set_option maxRecDepth 100000 in
theorem cpaPerOK_true : cpaPerOK = true := by decide

theorem cpa_per {site n : Nat} (h1 : 1 ≤ n) (h2 : n + 3 < 14) {D S : SymTerm} {z : Int}
    (hA : TL.cpa.lookup (site, n) = some (D, S, z)) :
    ∃ S', shiftS S = some S' ∧ TL.cpa.lookup (site, n + 3) = some (rn (ρL (256 * 3)) D, S', z) := by
  have hm := lookup_mem hA
  have := List.all_eq_true.mp cpaPerOK_true _ hm
  simp only [h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i D' S' z' hA'
    simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_eq_beq] at this
    obtain ⟨⟨hD, hS⟩, hz⟩ := this
    cases hs : shiftS S with
    | none => rw [hs] at hS; cases hS
    | some T =>
      rw [hs] at hS
      simp only [Option.any_some, beq_iff_eq] at hS
      refine ⟨T, rfl, ?_⟩
      rw [hA', hD, hS, hz]
  · cases this

end Sol.TcAnyS
