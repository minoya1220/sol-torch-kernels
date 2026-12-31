import Sol.TcAnyM.SrcT

/-! # The copy sources' lane bases in closed form -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.Poly

/-- `T` as a polynomial (`a 9 = T - 3`). -/
def PT : Poly := add (atom 9) (const 3)

/-- The A tile's base for the CTA and batch, and B's. -/
def baseAT : Poly := add (scale 16 (atom 4)) (scale 8192 (mul PT (add (atom 0) (mul mP (atom 7)))))
def baseBT : Poly := add (scale 16 (atom 5)) (scale 8192 (mul PT (add (atom 1) (mul nP (atom 7)))))

/-- The expected source of site number `i` (of `cpSites`) in lane `t`, less `128 n`. -/
def expQ (t i : Nat) : Poly :=
  add (if i % 8 < 4 then baseAT else baseBT)
    (add (scale (16 * (i % 4 : Int) + (t / 8 : Nat)) (scale 128 PT)) (const (16 * (t % 8 : Nat) + 128 * (i / 8 : Nat))))

/-- Site number `i`'s lanes match `expQ`. -/
def expOKi (i : Nat) : Bool := (List.range 128).all fun t => sub ((Qtab.getD i []).getD t []) (expQ t i) == []

set_option maxRecDepth 100000 in
theorem expOK_0 : expOKi 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_1 : expOKi 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_2 : expOKi 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_3 : expOKi 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_4 : expOKi 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_5 : expOKi 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_6 : expOKi 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_7 : expOKi 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_8 : expOKi 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_9 : expOKi 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_10 : expOKi 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_11 : expOKi 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_12 : expOKi 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_13 : expOKi 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_14 : expOKi 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_15 : expOKi 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_16 : expOKi 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_17 : expOKi 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_18 : expOKi 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_19 : expOKi 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_20 : expOKi 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_21 : expOKi 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_22 : expOKi 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem expOK_23 : expOKi 23 = true := by decide +kernel

theorem expOK_all : ∀ i < 24, expOKi i = true := by
  intro i hi
  interval_cases i
  · exact expOK_0
  · exact expOK_1
  · exact expOK_2
  · exact expOK_3
  · exact expOK_4
  · exact expOK_5
  · exact expOK_6
  · exact expOK_7
  · exact expOK_8
  · exact expOK_9
  · exact expOK_10
  · exact expOK_11
  · exact expOK_12
  · exact expOK_13
  · exact expOK_14
  · exact expOK_15
  · exact expOK_16
  · exact expOK_17
  · exact expOK_18
  · exact expOK_19
  · exact expOK_20
  · exact expOK_21
  · exact expOK_22
  · exact expOK_23

set_option maxRecDepth 100000 in
theorem idx_sites : ∀ i < 24, cpSites.idxOf (cpSites.getD i 0) = i := by decide +kernel

theorem Qof_eval {t i : Nat} (ht : t < 128) (hi : i < 24) (a : Nat → Int) :
    eval a (Qof t (cpSites.getD i 0)) = eval a (expQ t i) := by
  have h := List.all_eq_true.mp (expOK_all i hi) t (List.mem_range.mpr ht)
  simp only [beq_iff_eq] at h
  unfold Qof
  rw [idx_sites i hi]
  exact eval_sub_nil h

end Sol.TcAnyM.ThreadM
