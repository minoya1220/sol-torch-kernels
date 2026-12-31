import Sol.TcAnyM.KC.K16_0
import Sol.TcAnyM.KC.K16_1
import Sol.TcAnyM.KC.K16_2
import Sol.TcAnyM.KC.K16_3
import Sol.TcAnyM.KC.K16_4
import Sol.TcAnyM.KC.K16_5
import Sol.TcAnyM.KC.K16_6
import Sol.TcAnyM.KC.K16_7
import Sol.TcAnyM.KC.KD9_0
import Sol.TcAnyM.KC.KD9_1
import Sol.TcAnyM.KC.KD9_2
import Sol.TcAnyM.KC.KD9_3
import Sol.TcAnyM.KC.KD10_0
import Sol.TcAnyM.KC.KD10_1
import Sol.TcAnyM.KC.KD10_2
import Sol.TcAnyM.KC.KD10_3
import Sol.TcAnyM.KC.KD10_4
import Sol.TcAnyM.KC.KD10_5
import Sol.TcAnyM.KC.KD11_0
import Sol.TcAnyM.KC.KD11_1
import Sol.TcAnyM.KC.KD11_2
import Sol.TcAnyM.KC.KD11_3
import Sol.TcAnyM.KC.KD11_4
import Sol.TcAnyM.KC.KD11_5
import Sol.TcAnyM.KC.KD11_6
import Sol.TcAnyM.KC.Nodup

/-! # The key formula against the recorded runs (kernel-checked, in stretches of 520 steps) -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The key list of the drain for `T0` tiles. -/
def fwDOf : Nat → List (Nat × Kd × Nat × Option Nat)
  | 9 => fwD9
  | 10 => fwD10
  | _ => fwD11

theorem all_range_of {p : Nat → Bool} {n : Nat} (h : ∀ k, k < n → p k = true) : (List.range n).all p = true :=
  List.all_eq_true.mpr fun k hk => h k (List.mem_range.mp hk)

theorem of_range' {p : Nat → Bool} {a w k : Nat} (h : (List.range' a w).all p = true) (h1 : a ≤ k)
    (h2 : k < a + w) : p k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem chkK16_ok : (List.range 4134).all (fun k => fw16.lookup k == keyF 9 k) = true := by
  refine all_range_of fun k hk => ?_
  rcases (by omega : k / 520 = 0 ∨ k / 520 = 1 ∨ k / 520 = 2 ∨ k / 520 = 3 ∨ k / 520 = 4 ∨ k / 520 = 5 ∨ k / 520 = 6 ∨ k / 520 = 7) with h | h | h | h | h | h | h | h
  · exact of_range' chkK16_0 (by omega) (by omega)
  · exact of_range' chkK16_1 (by omega) (by omega)
  · exact of_range' chkK16_2 (by omega) (by omega)
  · exact of_range' chkK16_3 (by omega) (by omega)
  · exact of_range' chkK16_4 (by omega) (by omega)
  · exact of_range' chkK16_5 (by omega) (by omega)
  · exact of_range' chkK16_6 (by omega) (by omega)
  · exact of_range' chkK16_7 (by omega) (by omega)

theorem chkKD9_ok : (List.range (nOf 9)).all (fun j => (fwDOf 9).lookup j == keyF 9 (4134 + j)) = true := by
  refine all_range_of fun k hk => ?_
  have hk' : k < 2032 := hk
  rcases (by omega : k / 520 = 0 ∨ k / 520 = 1 ∨ k / 520 = 2 ∨ k / 520 = 3) with h | h | h | h
  · exact of_range' chkKD9_0 (by omega) (by omega)
  · exact of_range' chkKD9_1 (by omega) (by omega)
  · exact of_range' chkKD9_2 (by omega) (by omega)
  · exact of_range' chkKD9_3 (by omega) (by omega)

theorem chkKD10_ok : (List.range (nOf 10)).all (fun j => (fwDOf 10).lookup j == keyF 10 (4134 + j)) = true := by
  refine all_range_of fun k hk => ?_
  have hk' : k < 2610 := hk
  rcases (by omega : k / 520 = 0 ∨ k / 520 = 1 ∨ k / 520 = 2 ∨ k / 520 = 3 ∨ k / 520 = 4 ∨ k / 520 = 5) with h | h | h | h | h | h
  · exact of_range' chkKD10_0 (by omega) (by omega)
  · exact of_range' chkKD10_1 (by omega) (by omega)
  · exact of_range' chkKD10_2 (by omega) (by omega)
  · exact of_range' chkKD10_3 (by omega) (by omega)
  · exact of_range' chkKD10_4 (by omega) (by omega)
  · exact of_range' chkKD10_5 (by omega) (by omega)

theorem chkKD11_ok : (List.range (nOf 11)).all (fun j => (fwDOf 11).lookup j == keyF 11 (4134 + j)) = true := by
  refine all_range_of fun k hk => ?_
  have hk' : k < 3188 := hk
  rcases (by omega : k / 520 = 0 ∨ k / 520 = 1 ∨ k / 520 = 2 ∨ k / 520 = 3 ∨ k / 520 = 4 ∨ k / 520 = 5 ∨ k / 520 = 6) with h | h | h | h | h | h | h
  · exact of_range' chkKD11_0 (by omega) (by omega)
  · exact of_range' chkKD11_1 (by omega) (by omega)
  · exact of_range' chkKD11_2 (by omega) (by omega)
  · exact of_range' chkKD11_3 (by omega) (by omega)
  · exact of_range' chkKD11_4 (by omega) (by omega)
  · exact of_range' chkKD11_5 (by omega) (by omega)
  · exact of_range' chkKD11_6 (by omega) (by omega)

theorem chkKD_ok {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) :
    (List.range (nOf T0)).all (fun j => (fwDOf T0).lookup j == keyF T0 (4134 + j)) = true := by
  rcases h with rfl | rfl | rfl
  · exact chkKD9_ok
  · exact chkKD10_ok
  · exact chkKD11_ok

theorem fwD_nodup {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : ((fwDOf T0).map (·.1)).Nodup := by
  rcases h with rfl | rfl | rfl
  · exact fwD9_nodup
  · exact fwD10_nodup
  · exact fwD11_nodup

end Sol.TcAnyM
