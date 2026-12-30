import Sol.TcAnyM.AddrT
import Sol.TcAnyM.StwM
import Sol.Tc.Lit

/-! # The epilogue's addresses, for T tiles

As at K = 512, from the recorded symbolic-K tables (the same sites and tid-only addresses at every
tile count): each store's and load's shared address by thread and site; the stores 8-aligned and 8
bytes apart; and for each load element the store whose cell it reads (`wrTT`). The drains' store
tables carry the same addresses (`stwAddrOK`), and extending them keeps the addresses. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.PureCert

/-- Thread `t`'s store address at site `s`. -/
def stAT (t s : Nat) : Nat := match TL.stw.lookup s with | some (A, _) => ((evalTidOnly t A).getD 0).toNat | none => 0

/-- Thread `t`'s load address at site `s`. -/
def ldAT (t s : Nat) : Nat := match TL.ldv.lookup s with | some A => ((evalTidOnly t A).getD 0).toNat | none => 0

-- The writer of each load element, `16 * thread + store`, at `(32 * t + 4 * load + j)`.
set_option maxRecDepth 100000 in
#lit wrTT : List Nat :=
  let mp : Std.HashMap Nat Nat := (List.range 2048).foldl (fun mp e => mp.insert (stAT (e / 16) (711 + e % 16)) e) {}
  (List.range 4096).map fun x =>
    let A := ldAT (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
    (mp.get? (A - A % 8)).getD 0

/-- The recorded stores: sites 711 to 726, tid-only addresses with values for every thread. -/
def stwLOKT : Bool := TL.stw.map (·.1) == List.range' 711 16 &&
  TL.stw.all fun (_, A, _) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

/-- The recorded loads: sites 749 to 756, tid-only addresses with values for every thread. -/
def ldvLOKT : Bool := TL.ldv.map (·.1) == List.range' 749 8 &&
  TL.ldv.all fun (_, A) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

set_option maxRecDepth 100000 in
theorem stwLOKT_ok : stwLOKT = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ldvLOKT_ok : ldvLOKT = true := by decide +kernel

/-- The drains' store tables have the recorded sites and addresses. -/
def stwAddrEq : List (Nat × SymTerm × SymTerm) → List (Nat × SymTerm × SymTerm) → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.1 == b.1 && symTermEq a.2.1 b.2.1) && stwAddrEq as bs
  | _, _ => false

theorem stwAddrEq_sound : ∀ {l₁ l₂ : List (Nat × SymTerm × SymTerm)}, stwAddrEq l₁ l₂ = true →
    l₁.map (fun e => (e.1, e.2.1)) = l₂.map (fun e => (e.1, e.2.1))
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [stwAddrEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [List.map_cons, List.map_cons, h1, (symTermEq_iff _ _).mp h2, stwAddrEq_sound h3]
  | [], _ :: _, h => by simp [stwAddrEq] at h
  | _ :: _, [], h => by simp [stwAddrEq] at h

def stwAddrOK (stw : List (Nat × SymTerm × SymTerm)) : Bool := stwAddrEq stw TL.stw

set_option maxRecDepth 100000 in
theorem stwAddr9_ok : stwAddrOK stw9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem stwAddr10_ok : stwAddrOK stw10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem stwAddr11_ok : stwAddrOK stw11 = true := by decide +kernel

/-- The stores' 8-byte slots, by `16 * thread + store`. -/
def stSlotLT : List Nat := (List.range 2048).map fun e => stAT (e / 16) (711 + e % 16) / 8

def stAlOKT : Bool := (List.range 2048).all fun e => stAT (e / 16) (711 + e % 16) % 8 == 0

set_option maxRecDepth 100000 in
theorem stAlOKT_ok : stAlOKT = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stSlotsOKT_ok : chainLt (msort 12 stSlotLT) = true := by decide +kernel

/-- Load element `x` reads the cell of store `e`: the 8-byte block holding it. -/
def wrAtT (x e : Nat) : Bool :=
  let A := ldAT (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
  decide (e < 2048) && stAT (e / 16) (711 + e % 16) == A - A % 8 && A % 4 == 0

/-- Each load element from `x` on in `l` checks. -/
def wrChkT : Nat → List Nat → Bool
  | _, [] => true
  | x, e :: l => wrAtT x e && wrChkT (x + 1) l

/-- The writers of load elements `512 * n` to `512 * n + 511`. -/
def wrOKT (n : Nat) : Bool := wrChkT (512 * n) ((wrTT.drop (512 * n)).take 512)

theorem wrLenT_ok : wrTT.length = 4096 := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOKT_0 : wrOKT 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_1 : wrOKT 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_2 : wrOKT 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_3 : wrOKT 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_4 : wrOKT 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_5 : wrOKT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_6 : wrOKT 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem wrOKT_7 : wrOKT 7 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
