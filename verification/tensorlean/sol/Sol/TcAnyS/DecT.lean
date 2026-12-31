import Sol.TcAnyS.KS

/-! # The tile-count decisions as facts about the tile count

The symbolic trace leaves two branches to the tile count `T`: the loop guard `%p45` (the loop counter
`-T + m` is nonzero) and the copy-issue test `%p43` (`c ≥ T - 2`). Their guard terms are fixed
except for `m` and `c`; here `decK T` on them is computed for every `T` in range. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Poly Sol.TcKS.GemmRunG

/-- The tile count as the trace's terms hold it: `3 + ((K >> 6) - 3)`. -/
def tT : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩) (.const 3)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 12 .w32)) (.const 6)) (.const 3))

theorem pev_param12 (T t : Nat) (h3 : 3 ≤ T) :
    pev (CtK T t) (.var (.param 12 .w32)) = some [([], 64 * (T : Int))] := by
  simp only [pev, CtK, vmapT, vmap0, pvalG, kP, sub9, Option.map_some]
  rw [show scale 64 (add (Tc.Poly.const 3) (atom 9)) = [([], 192), ([9], 64)] by decide]
  simp only [List.map, List.filter, List.count_nil, List.count_cons, pow_zero, mul_one, Tc.Poly.norm,
    List.foldr, ins, sortMono]
  simp only [beq_self_eq_true, if_true, zero_add, pow_one, ne_eq, not_true_eq_false, decide_false]
  by_cases hT : T = 3
  · subst hT; decide
  · have e1 : (64 : Int) * ((T : Int) - 3) ≠ 0 := by omega
    simp only [e1, if_false, sortMono, ins, List.nil_eq, reduceCtorEq, if_false]
    have e2 : ¬((192 : Int) + 64 * ((T : Int) - 3) = 0) := by omega
    simp only [e2, if_false, Option.some.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    ring_nf
    simp only [ite_true]


theorem asConst_single (c : Int) : asConst [([], c)] = some c := rfl

theorem asConst_const (c : Int) : asConst (Tc.Poly.const c) = some c := by
  unfold Tc.Poly.const; split_ifs with h <;> simp [asConst, h]

theorem pev_tT (T t : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) :
    pev (CtK T t) tT = some (Tc.Poly.const T) := by
  have hv : (CtK T t).vmap (.param 12 .w32) = some [([], 64 * (T : Int))] := by
    simpa only [pev] using pev_param12 T t h3
  have hs : toSigned Width.w32 (64 * (T : Int)) = 64 * T := by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  have hd : 64 * (T : Int) / 2 ^ min (6 : Int).toNat 32 % 2 ^ 32 = T := by
    rw [show min (6 : Int).toNat 32 = 6 by rfl]
    rw [show (64 : Int) * T / 2 ^ 6 = T by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht : toSigned Width.w32 (T : Int) = T := by simp only [toSigned, Width.bits]; split_ifs <;> omega
  have h33 : toSigned Width.w32 (3 : Int) = 3 := by decide
  have hsub : ((T : Int) - 3) % 2 ^ 32 = T - 3 := Int.emod_eq_of_lt (by omega) (by omega)
  have hadd : (3 + ((T : Int) - 3)) % 2 ^ 64 = T := by
    rw [show (3 : Int) + (T - 3) = T by ring]; exact Int.emod_eq_of_lt (by omega) (by omega)
  simp only [tT, pev, hv, Option.bind_eq_bind, Option.bind_some, asConst_single,
    asConst_const, Fn2.eval, IBin.eval, ITy.read, Option.map_some, if_true, Width.bits, hs]
  rw [show (64 : Int) * T / 2 ^ min (6 : Int).toNat 32 % 2 ^ 32 = T from hd]
  simp only [asConst_const, ht, h33, hsub, reduceCtorEq, if_false, hadd]


/-- `m` increments by one of `x`, as the loop counter grows. -/
def incs : Nat → SymTerm → SymTerm
  | 0, x => x
  | m + 1, x => .app2 (.ibin .add ⟨.s, .w32⟩) (incs m x) (.const 1)

/-- The loop counter after `m` increments: `-T + m`. -/
def cnt (m : Nat) : SymTerm := incs m (.app1 (.iun .neg ⟨.s, .w32⟩) tT)

theorem toSigned_small (z : Int) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : toSigned Width.w32 (z % 2 ^ 32) = z := by
  simp only [toSigned, Width.bits]
  split_ifs <;> omega

theorem pev_cnt (T t m : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hm : m ≤ 2000) :
    pev (CtK T t) (cnt m) = some (Tc.Poly.const (((m : Int) - T) % 2 ^ 32)) := by
  induction m with
  | zero =>
    simp only [cnt, incs, pev, pev_tT T t h3 h4, Option.bind_eq_bind, Option.bind_some, asConst_const,
      Fn1.eval, Option.map_some]
    simp only [Width.bits, Nat.cast_zero, zero_sub]
  | succ m ih =>
    have ih := ih (by omega)
    simp only [cnt, incs] at ih ⊢
    simp only [pev, ih, Option.bind_eq_bind, Option.bind_some, asConst_const, Fn2.eval, IBin.eval, ITy.read,
      Option.map_some, if_true, Width.bits]
    rw [toSigned_small _ (by omega) (by omega), show toSigned Width.w32 1 = 1 by decide]
    congr 2
    push_cast; ring_nf

/-- The loop guard after `m` increments. -/
def g45 (m : Nat) : SymTerm := .app2 (.setp .ne ⟨.b, .w32⟩) (cnt m) (.const 0)

theorem decOfK_g45 (T t m : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hm : m ≤ 2000) :
    decOfK T t (g45 m) = some (decide (m ≠ T)) := by
  simp only [decOfK, g45, pev, pev_cnt T t m h3 h4 hm, Option.bind_eq_bind, Option.bind_some, asConst_const,
    Fn2.eval]
  have hb : (Basic.b = Basic.s) = False := by simp
  simp only [hb, if_false, Option.map_some, Option.bind_some, asConst_const, Cmp.eval]
  by_cases hmt : m = T
  · subst hmt; simp
  · have hne : ¬ ((4294967296 : Int) ∣ (m : Int) - T) := by omega
    simp [hne, hmt]


/-- The copy-issue test at loop counter `c`: `c ≥ 1 + ((K >> 6) - 3)`, i.e. `c ≥ T - 2`. -/
def g43 (c : Nat) : SymTerm :=
  .app2 (.setp .ge ⟨.s, .w32⟩) (.const c)
    (.app2 (.ibin .add ⟨.u, .w64⟩) (.const 1)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 12 .w32)) (.const 6)) (.const 3)))

theorem decOfK_g43 (T t c : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hc : c ≤ 2000) :
    decOfK T t (g43 c) = some (decide (T ≤ c + 2)) := by
  have hv : (CtK T t).vmap (.param 12 .w32) = some [([], 64 * (T : Int))] := by
    simpa only [pev] using pev_param12 T t h3
  have hs : toSigned Width.w32 (64 * (T : Int)) = 64 * T := by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  have hd : 64 * (T : Int) / 2 ^ min (6 : Int).toNat 32 % 2 ^ 32 = T := by
    rw [show min (6 : Int).toNat 32 = 6 by rfl]
    rw [show (64 : Int) * T / 2 ^ 6 = T by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht : toSigned Width.w32 (T : Int) = T := by simp only [toSigned, Width.bits]; split_ifs <;> omega
  have h33 : toSigned Width.w32 (3 : Int) = 3 := by decide
  have hsub : ((T : Int) - 3) % 2 ^ 32 = T - 3 := Int.emod_eq_of_lt (by omega) (by omega)
  have hadd : (1 + ((T : Int) - 3)) % 2 ^ 64 = T - 2 := by
    rw [show (1 : Int) + (T - 3) = T - 2 by ring]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hc' : toSigned Width.w32 (c : Int) = c := by simp only [toSigned, Width.bits]; split_ifs <;> omega
  have ht2 : toSigned Width.w32 ((T : Int) - 2) = T - 2 := by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  simp only [decOfK, g43, pev, hv, Option.bind_eq_bind, Option.bind_some, asConst_single,
    asConst_const, Fn2.eval, IBin.eval, ITy.read, Option.map_some, if_true, Width.bits, hs]
  rw [show (64 : Int) * T / 2 ^ min (6 : Int).toNat 32 % 2 ^ 32 = T from hd]
  simp only [asConst_const, ht, h33, hsub, reduceCtorEq, if_false, hadd, Option.map_some, Option.bind_some,
    hc', ht2, Cmp.eval]
  by_cases hle : T ≤ c + 2
  · have : ((T : Int) - 2) ≤ c := by omega
    simp [hle, this]
  · have : ¬ ((T : Int) - 2) ≤ c := by omega
    simp [hle, this]


theorem decK_of_all {T : Nat} {g : SymTerm} {b : Bool} (h : ∀ t, decOfK T t g = some b) : decK T g = some b := by
  simp only [decK, h, beq_self_eq_true, List.all_eq_true, implies_true, if_true]

/-- The loop guard after `m` increments decides "`m` is not the tile count", for every tile count. -/
theorem decK_g45 (T m : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hm : m ≤ 2000) :
    decK T (g45 m) = some (decide (m ≠ T)) :=
  decK_of_all fun t => decOfK_g45 T t m h3 h4 hm

/-- The copy-issue test at counter `c` decides "`c` is at least the tile count less 2". -/
theorem decK_g43 (T c : Nat) (h3 : 3 ≤ T) (h4 : T ≤ 1003) (hc : c ≤ 2000) :
    decK T (g43 c) = some (decide (T ≤ c + 2)) :=
  decK_of_all fun t => decOfK_g43 T t c h3 h4 hc

end Sol.TcAnyS
