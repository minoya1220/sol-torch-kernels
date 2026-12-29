import Sol.TcAny.Rename
import Reconstruct.PureCert

/-! # Renaming the register file

The second layer of the trip lemma: a pure register file with each term renamed, and its reads
(`get`, `opnd`, `addr`, `guard`) and writes (`set`) commuting with the renaming. The renaming must fix
the registers' initial variables, which stand for a register never written. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

variable {ρ : Var → Var}

/-- `pr` with each term renamed by `ρ`. -/
def rnR (ρ : Var → Var) (pr : PureRegs) : PureRegs :=
  { entries := pr.entries.map fun (p : RegKey × SymTerm) => (p.1, rn ρ p.2), base := rn ρ pr.base }

theorem lookup_map_rn (l : List (RegKey × SymTerm)) (k : RegKey) :
    (l.map fun (p : RegKey × SymTerm) => (p.1, rn ρ p.2)).lookup k = (l.lookup k).map (rn ρ) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k', t⟩
    simp only [List.map_cons, List.lookup]
    cases k == k' <;> simp [ih]

theorem get_rn (hI : ∀ c i, ρ (.initReg c i) = .initReg c i) (pr : PureRegs) (τ : Ty) (i : Nat) :
    (rnR ρ pr).get τ i = rn ρ (pr.get τ i) := by
  simp only [PureRegs.get, rnR, lookup_map_rn]
  cases pr.entries.lookup (tyCode τ, i) <;> simp [hI]

theorem assocSet_map_rn (l : List (RegKey × SymTerm)) (k : RegKey) (v : SymTerm) :
    (assocSet l k v).map (fun (p : RegKey × SymTerm) => (p.1, rn ρ p.2)) =
      assocSet (l.map fun (p : RegKey × SymTerm) => (p.1, rn ρ p.2)) k (rn ρ v) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k', t⟩
    simp only [assocSet, List.map_cons]
    split_ifs <;> simp [ih]

theorem set_rn (pr : PureRegs) (τ : Ty) (i : Nat) (v : SymTerm) :
    rnR ρ (pr.set τ i v) = (rnR ρ pr).set τ i (rn ρ v) := by
  simp only [PureRegs.set, rnR, assocSet_map_rn]

theorem sharedAddr_rn (hρ : Function.Injective ρ) (pr : PureRegs) (w : Width) (off : Int) :
    (rnR ρ pr).sharedAddr w off = rn ρ (pr.sharedAddr w off) := by
  simp only [PureRegs.sharedAddr, rnR]
  cases h : pr.base <;> simp [pureMk2_eq, rn_mk2 hρ]

theorem opnd_rn (hρ : Function.Injective ρ) (hI : ∀ c i, ρ (.initReg c i) = .initReg c i)
    (pr : PureRegs) {τ : Ty} (o : Operand τ) : (rnR ρ pr).opnd o = rn ρ (pr.opnd o) := by
  cases o with
  | reg x => simp only [PureRegs.opnd, get_rn hI]
  | imm z => cases τ <;> simp [PureRegs.opnd]
  | shared off => cases τ <;> simp [PureRegs.opnd, sharedAddr_rn hρ]

theorem addr_rn (hρ : Function.Injective ρ) (hI : ∀ c i, ρ (.initReg c i) = .initReg c i)
    (pr : PureRegs) {τ : Ty} (a : Address τ) : (rnR ρ pr).addr a = rn ρ (pr.addr a) := by
  cases τ with
  | pred => cases a <;> rfl
  | bits w =>
    cases a with
    | reg x off =>
      simp only [PureRegs.addr, get_rn hI]
      split_ifs <;> simp [pureMk2_eq, rn_mk2 hρ]
    | imm z => simp [PureRegs.addr]
    | wide x off =>
      simp only [PureRegs.addr, get_rn hI, pureMk1_eq, pureMk2_eq]
      split_ifs <;> simp [rn_mk2 hρ, rn_mk1 hρ]
    | shared off => simp [PureRegs.addr, sharedAddr_rn hρ]

theorem guard_rn (hρ : Function.Injective ρ) (hI : ∀ c i, ρ (.initReg c i) = .initReg c i)
    (pr : PureRegs) (g : Guard) : (rnR ρ pr).guard g = rn ρ (pr.guard g) := by
  simp only [PureRegs.guard, get_rn hI, pureMk1_eq]
  split_ifs <;> simp [rn_mk1 hρ]

end Sol.TcAny
