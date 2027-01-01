import Sol.Tc.GemmRunE
import Sol.Tc.PolySound
import Sol.NzDiv

/-! # The symbolic launch's register map and branch decisions are sound

For thread `t` with symbol values `a` (within `Bd`), `ceG t a` is the integer assignment the
context `CT t` describes. Where it agrees with the valuation (`ConcSound`), the register map `rmG`
keeps every register reading (`rmG_sound`) and each branch decision `decAllG` takes is the guard's
value (`decAllG_sound`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.Tc.GemmRunE
open Sol.Tc.Poly

variable [Sol.Tc.GemmRunG.GK]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Thread `t`'s integer assignment from the symbol values `a`. -/
def ceG (t : Nat) (a : Nat → Int) : Var → Option ℤ := fun v => (vmapT t v).map (eval a)

theorem good_CT (t : Nat) {a : Nat → Int} (ha : InB Bd a) : Good (CT t) (ceG t a) a :=
  ⟨ha, fun v p h => by simp only [CT] at h; simp [ceG, h]⟩

theorem vmap0_sub (t : Nat) (v : Var) (p : Poly) (h : vmap0 v = some p) : vmapT t v = some p := by
  cases v <;> first | (simp [vmap0] at h; done) | exact h

theorem good_C0 (t : Nat) {a : Nat → Int} (ha : InB Bd a) : Good C0 (ceG t a) a :=
  (good_CT t ha).weaken rfl (fun v p h => vmap0_sub t v p h)

theorem mem_lanes' {i : Nat} (hi : i < 128) : i ∈ Sol.Tc.GemmRun.lanes := List.mem_range.mpr hi

section
variable {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat} {a : Nat → Int}

theorem evalV_of (hce : Sol.ConcSound (ceG t a) envV M₀) {x : SymTerm} {z : ℤ}
    (h : x.eval (ceG t a) = some z) : x.evalVal envV M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ hce.var hce.cell x h

theorem rebuild_sound (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) {τ : Ty} {x : SymTerm}
    {v : τ.Holds 𝕜} {p : Poly} (hev : x.eval (ceG t a) = some (eval a p)) (hr : ReadsVal envV M₀ τ x v) :
    ReadsVal envV M₀ τ (rebuild x p) v := by
  unfold rebuild
  split
  · rename_i c hc
    rw [eval_of_asConst hc] at hev
    exact Sol.readsVal_const_of_eval hr (evalV_of hce hev)
  · dsimp only
    split
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hp, hm⟩ := hok
      have ht := pev_sound (good_C0 t ha) _ hp
      simp only [mk1Plain, Bool.and_eq_true, symTermEq_iff] at hm
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hm
      exact Sol.readsVal_of_eval_eq hr (evalV_of hce hev) (evalV_of hce ht) h1 h2 h3 h4 h5 h6 h7
    · exact hr

theorem rmG_sound (ht : t < 128) (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) :
    Sol.RegMapSound rmG envV M₀ := by
  intro τ x v hr
  unfold rmG uniP
  split
  · exact hr
  · split
    · rename_i p hp
      exact rebuild_sound ha hce (pev_sound (good_C0 t ha) _ hp) hr
    · split
      · rename_i p hp
        split
        · rename_i hall
          have hpt := List.all_eq_true.mp hall t (mem_lanes' ht)
          simp only [beq_iff_eq] at hpt
          exact rebuild_sound ha hce (pev_sound (good_CT t ha) _ hpt) hr
        · exact hr
      · exact hr

theorem decOfG_sound (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) {g : SymTerm} {b : Bool}
    (h : decOfG t g = some b) : g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  unfold decOfG at h
  rcases hp : pev (CT t) g with _ | p <;> rw [hp] at h
  · cases h
  simp only [Option.bind_some] at h
  have he := pev_sound (good_CT t ha) _ hp
  rcases hc : asConst p with _ | c <;> rw [hc] at h
  · cases h
  rw [eval_of_asConst hc] at he
  by_cases h1 : c = 1
  · subst h1; simp only [Option.some.injEq] at h; subst h; simpa using evalV_of hce he
  · by_cases h0 : c = 0
    · subst h0; simp only [Option.some.injEq] at h; subst h; simpa using evalV_of hce he
    · split at h
      · rename_i heq; cases heq; exact absurd rfl h1
      · rename_i heq; cases heq; exact absurd rfl h0
      · cases h

theorem decAllG_sound (ht : t < 128) (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decAllG g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decAllG at h
  rcases h0 : decOfG 0 g with _ | b0 <;> rw [h0] at h
  · cases h
  simp only at h
  split at h
  · rename_i hall
    cases h
    have hi := List.all_eq_true.mp hall t (mem_lanes' ht)
    simp only [beq_iff_eq] at hi
    exact decOfG_sound ha hce hi
  · cases h

end

theorem land_mask64 (n : Nat) (hn : n < 2 ^ 32) : n &&& 4294967232 = n / 64 * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show n / 64 * 64 = (n >>> 6) <<< 6 by simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    show (4294967232 : Nat) = (2 ^ 26 - 1) <<< 6 by norm_num, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h6 : 6 ≤ i
  · by_cases h32 : i < 32
    · simp [h6, Nat.add_sub_cancel' h6, show i - 6 < 26 by omega]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h6, this, Nat.add_sub_cancel' h6, show ¬ i - 6 < 26 by omega]
  · simp [h6]

theorem gHalf_eval {env : Var → Option ℤ} {off : Nat} {s : SReg} {X c : ℤ}
    (hX : env (.param off .w32) = some X) (hc : env (.sreg s) = some c)
    (h0 : 0 < X) (h1 : X < 2 ^ 31) (hc0 : 0 ≤ c) (hlt : c < (X + 63) / 64) :
    (gHalf off s).eval env = some 0 := by
  have hX' : X.toNat < 2 ^ 32 := by omega
  have hl := land_mask64 X.toNat hX'
  have hnn : ((X.toNat : ℤ)) = X := Int.toNat_of_nonneg h0.le
  have hb : ¬ ((2:ℤ) ^ (32 - 1) ≤ X) := by norm_num; omega
  have hm : X % 2 ^ 32 = X := Int.emod_eq_of_lt h0.le (by omega)
  have hq : 0 ≤ X / 64 := Int.ediv_nonneg h0.le (by norm_num)
  have hq' : X / 64 < 2 ^ 26 := by omega
  simp only [gHalf, SymTerm.eval, hX, hc, Fn2.eval, Fn3.eval, IBin.eval, ITy.read, s32E, b32E, toSigned, bitsOf,
    Width.bits, Option.bind_eq_bind, Option.bind_some, if_true, hb, if_false, add_zero, hm, Cmp.eval,
    show ((4294967232 : ℤ) % 2 ^ 32).toNat = 4294967232 by norm_num, show (6 : ℤ).toNat = 6 by rfl,
    show min 6 32 = 6 by rfl, show (2:ℤ) ^ 6 = 64 by norm_num, Basic.noConfusion, reduceCtorEq, ↓reduceIte, hl]
  have hn32 : ((2:ℤ) ^ (32 - 1)) = 2147483648 := by norm_num
  have hXm : (X % 2 ^ 32).toNat = X.toNat := by rw [hm]
  have hc' : c < 2147483648 := by omega
  have hd : X / 64 % 2 ^ 32 = X / 64 := Int.emod_eq_of_lt hq (by omega)
  simp only [Option.map_some, Option.bind_some, hn32, add_zero, hm, hXm, hl, hd,
    show ¬ (2147483648:ℤ) ≤ 0 by norm_num, ite_false, show ¬ (2147483648:ℤ) ≤ X by omega,
    show ¬ (2147483648:ℤ) ≤ X / 64 by omega, show ¬ (2147483648:ℤ) ≤ c by omega]
  have hcast : (((X.toNat / 64 * 64 : ℕ)) : ℤ) = X / 64 * 64 := by push_cast; rw [hnn]
  rw [hcast, Int.emod_eq_of_lt (by omega) (by omega)]
  by_cases hr : X % 64 = 0
  · have : X = X / 64 * 64 := by omega
    simp only [show ¬ (X ≠ X / 64 * 64) from fun h => h this, decide_false, Bool.false_eq_true, ite_false,
      show ((0:ℤ) = 1) = False by norm_num]
    simp
    omega
  · have : X ≠ X / 64 * 64 := by omega
    simp only [this, ne_eq, not_false_eq_true, decide_true, ite_true]
    simp
    omega

section
variable {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat} {a : Nat → Int}

theorem gExitE_eval (ha : InB Bd a) : gExitE.eval (ceG t a) = some 0 := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h9 := ha 9; have h10 := ha 10
  simp only [Bd] at h0 h1 h2 h3 h9 h10
  norm_num at h0 h1 h2 h3 h9 h10
  have hN := gHalf_eval (env := ceG t a) (off := 40) (s := .ctaidY) (X := 64 * (a 1 + a 3) + (8 + 8 * a 10)) (c := a 1)
    (by simp [ceG, vmapT, vmap0, pvalG, nP]) (by simp [ceG, vmapT, vmap0]) (by omega) (by omega) (by omega) (by omega)
  have hM := gHalf_eval (env := ceG t a) (off := 8) (s := .ctaidX) (X := 64 * (a 0 + a 2) + (1 + a 9)) (c := a 0)
    (by simp [ceG, vmapT, vmap0, pvalG, mP]) (by simp [ceG, vmapT, vmap0]) (by omega) (by omega) (by omega) (by omega)
  simp only [gExitE, SymTerm.eval, hN, hM, Option.bind_eq_bind, Option.bind_some, Fn2.eval]
  rfl

theorem decAllE_sound (ht : t < 128) (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decAllE g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decAllE at h
  rcases h0 : decAllG g with _ | b0 <;> rw [h0] at h
  · by_cases heq : symTermEq g gExitE = true
    · rw [if_pos heq] at h
      cases h
      rw [(symTermEq_iff _ _).1 heq]
      simpa using evalV_of hce (gExitE_eval ha)
    · rw [if_neg heq] at h; cases h
  · cases h; exact decAllG_sound ht ha hce g _ h0

end

end Sol.Tc.GemmRunE

