import Sol.Tc.PolyEval

/-! # `pev` is sound

Under an assignment that agrees with the context (`Good`), a term that `pev` sends to a polynomial
evaluates to that polynomial's value (`pev_sound`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.Tc.Poly

variable {B : Nat → Nat} {a : Nat → Int}

theorem rdP_sound (h : InB B a) {t : ITy} {p x : Poly} (hr : rdP B t p = some x) :
    t.read (eval a p) = eval a x := by
  unfold rdP at hr
  unfold ITy.read
  split at hr
  · rename_i hs
    rw [if_pos hs]
    split at hr
    · rename_i c hc
      cases hr; rw [eval_of_asConst hc, eval_const]
    · split at hr
      · rename_i hin
        cases hr
        have := nonneg_lt h hin
        unfold toSigned; rw [if_neg (by omega)]
      · cases hr
  · rename_i hs
    rw [if_neg hs]; cases hr; rfl

theorem bitsOf_read (t : ITy) (z : ℤ) : bitsOf t.width (t.read z) = bitsOf t.width z := by
  unfold ITy.read; split
  · unfold toSigned bitsOf; split
    · congr 1; rw [Int.sub_emod_right]
    · rfl
  · rfl

theorem bitsOf_of_lt {w : Width} {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) : bitsOf w z = z.toNat := by
  unfold bitsOf; rw [Int.emod_eq_of_lt h0 h1]

theorem cmpOf_sound (h : InB B a) {c : Cmp} {p q : Poly} {b : Bool} (hc : cmpOf B c p q = some b) :
    c.eval (eval a p) (eval a q) = b := by
  unfold cmpOf at hc
  dsimp only at hc
  have hb := ival_sound h (sub q p)
  rw [eval_sub] at hb
  rw [cmp_shift]
  split at hc
  · cases hc; exact cmp_pos c (by omega)
  · split at hc
    · cases hc; exact cmp_neg c (by omega)
    · split at hc
      · cases hc; rename_i hz; rw [show eval a q - eval a p = 0 by omega]
      · cases hc

theorem eval_nonneg_dvd {k : Int} {p : Poly} (hd : allDvd k p = true) :
    eval a p = k * eval a (divBy k p) := eval_divBy a hd

set_option maxHeartbeats 1000000 in
theorem pev2_sound (h : InB B a) {f : Fn2} {p q r : Poly} (he : pev2 B f p q = some r) :
    f.eval (eval a p) (eval a q) = some (eval a r) := by
  unfold pev2 at he
  split at he
  · -- add
    rename_i t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    split at he
    · rename_i hin; cases he
      simp only [Fn2.eval, IBin.eval, rdP_sound h hx, rdP_sound h hy, Option.map_some]
      rw [← eval_add, mod_eq h hin]
    · cases he
  · -- sub
    rename_i t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    split at he
    · rename_i hin; cases he
      simp only [Fn2.eval, IBin.eval, rdP_sound h hx, rdP_sound h hy, Option.map_some]
      rw [← eval_sub, mod_eq h hin]
    · cases he
  · -- mulLo
    rename_i t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    split at he
    · rename_i hin; cases he
      simp only [Fn2.eval, IBin.eval, rdP_sound h hx, rdP_sound h hy, Option.map_some]
      rw [← eval_mul, mod_eq h hin]
    · cases he
  · -- div
    rename_i t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    rcases hc : asConst y with _ | c <;> rw [hc] at he; · cases he
    simp only [Option.bind_some] at he
    split at he
    · rename_i hcond; cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hc0, hlo⟩, hd⟩, hin⟩ := hcond
      have hyc : eval a y = c := eval_of_asConst hc
      have hxb := ival_sound h x
      have hdx := eval_divBy a hd
      simp only [Fn2.eval, IBin.eval, rdP_sound h hx, rdP_sound h hy, hyc]
      rw [if_neg (by omega)]
      simp only [↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega), hdx, Int.mul_ediv_cancel_left _ (by omega), mod_eq h hin]
    · cases he
  · -- rem
    rename_i t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    rcases hc : asConst y with _ | c <;> rw [hc] at he; · cases he
    simp only [Option.bind_some] at he
    split at he
    · rename_i hcond; cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hc0, hlo⟩, hd⟩ := hcond
      have hyc : eval a y = c := eval_of_asConst hc
      have hdx := eval_divBy a hd
      simp only [Fn2.eval, IBin.eval, rdP_sound h hx, rdP_sound h hy, hyc]
      rw [if_neg (by omega)]
      simp only [show ¬ (IBin.rem = IBin.div) by decide, ↓reduceIte, Option.map_some, Option.some.injEq,
        eval_nil]
      rw [Int.tmod_eq_emod_of_nonneg (by have := ival_sound h x; omega), hdx, Int.mul_emod_right]
      simp
    · cases he
  · -- and
    rename_i t
    split at he
    · rename_i c hc
      split at he
      · rename_i k hk
        split at he
        · rename_i hcond; cases he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hkw, hd⟩, hin⟩ := hcond
          have hqc : eval a q = c := eval_of_asConst hc
          have hk' := log2Exact_eq hk
          obtain ⟨hp0, hp1⟩ := nonneg_lt h hin
          have hbc : bitsOf t.width c < 2 ^ t.width.bits := by
            unfold bitsOf
            have := Int.emod_lt_of_pos c (show (0:ℤ) < 2 ^ t.width.bits by positivity)
            have h0 := Int.emod_nonneg c (show (2:ℤ) ^ t.width.bits ≠ 0 by positivity)
            have : ((c % 2 ^ t.width.bits).toNat : ℤ) < ((2 ^ t.width.bits : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg h0]; push_cast; exact this
            exact_mod_cast this
          have hmask : bitsOf t.width c = 2 ^ t.width.bits - 2 ^ k := by omega
          simp only [Fn2.eval, IBin.eval, bitsOf_read, hqc, Option.map_some]
          rw [bitsOf_of_lt hp0 hp1, hmask]
          have hdvd : 2 ^ k ∣ (eval a p).toNat := by
            have e := eval_divBy a hd
            have hdiv0 : 0 ≤ eval a (divBy (2 ^ k) p) := by
              have : (0:ℤ) < 2 ^ k := by positivity
              nlinarith
            refine ⟨(eval a (divBy (2 ^ k) p)).toNat, ?_⟩
            have : (eval a p) = ((2 ^ k : ℕ) : ℤ) * (eval a (divBy (2 ^ k) p)) := by push_cast; exact e
            rw [this, Int.toNat_mul (by positivity) hdiv0, Int.toNat_natCast]
          have hlt : (eval a p).toNat < 2 ^ t.width.bits := by
            have : (eval a p).toNat < ((2 ^ t.width.bits : ℕ) : ℤ) := by push_cast; omega
            exact_mod_cast this
          rw [and_high_mask _ k _ hkw hlt hdvd, Int.toNat_of_nonneg hp0, Int.emod_eq_of_lt hp0 hp1]
        · cases he
      · cases he
    · cases he
  · -- or
    rename_i t
    dsimp only at he
    split at he
    · rename_i hcond; cases he
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨hd, hinp⟩, hinq⟩, hins⟩ := hcond
      obtain ⟨hp0, hp1⟩ := nonneg_lt h hinp
      obtain ⟨hq0, hq1⟩ := nonneg_lt h hinq
      obtain ⟨hs0, hs1⟩ := nonneg_lt h hins
      rw [eval_add] at hs0 hs1
      set k := bitLen (ival B q).2
      have e := eval_divBy a hd
      have hy0 : 0 ≤ eval a (divBy (2 ^ k) p) := by
        have : (0:ℤ) < 2 ^ k := by positivity
        nlinarith
      simp only [Fn2.eval, IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq]
      rw [bitsOf_of_lt hp0 hp1, bitsOf_of_lt hq0 (by omega)]
      have hpn : (eval a p).toNat = 2 ^ k * (eval a (divBy (2 ^ k) p)).toNat := by
        have : (eval a p) = ((2 ^ k : ℕ) : ℤ) * (eval a (divBy (2 ^ k) p)) := by push_cast; exact e
        rw [this, Int.toNat_mul (by positivity) hy0, Int.toNat_natCast]
      have hqk : (eval a q).toNat < 2 ^ k := by
        have : ((eval a q).toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hq0]; push_cast; exact hq1
        exact_mod_cast this
      rw [hpn, or_low _ _ _ hqk, eval_add]
      push_cast
      rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hq0, ← e]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · split at he
      · rename_i c hc
        split at he
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨hd, hr0⟩, hc0⟩, hcw⟩, hinp⟩ := hcond
          split at he
          · rename_i hins; cases he
            obtain ⟨hp0, hp1⟩ := nonneg_lt h hinp
            have hqc : eval a q = c := eval_of_asConst hc
            set r := constOf p
            set kk := bitLen (max r c)
            have hrk : r < 2 ^ kk := lt_of_le_of_lt (le_max_left r c) (lt_bitLen _)
            have hck : c < 2 ^ kk := lt_of_le_of_lt (le_max_right r c) (lt_bitLen _)
            have hsplit := eval_constOf a p
            have e := eval_divBy a hd
            set y := eval a (divBy (2 ^ kk) (dropConst p))
            have hpos : (0:ℤ) < 2 ^ kk := by positivity
            have hy0 : 0 ≤ y := by
              by_contra hneg
              have : 2 ^ kk * y ≤ - 2 ^ kk := by nlinarith
              omega
            simp only [Fn2.eval, IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq, hqc]
            rw [bitsOf_of_lt hp0 hp1, bitsOf_of_lt hc0 hcw]
            have hpn : (eval a p).toNat = 2 ^ kk * y.toNat + r.toNat := by
              have : eval a p = ((2 ^ kk : ℕ) : ℤ) * y + r := by push_cast; rw [hsplit, e]; ring
              rw [this]
              have h1 : (0:ℤ) ≤ ((2 ^ kk : ℕ) : ℤ) * y := by positivity
              rw [Int.toNat_add h1 hr0, Int.toNat_mul (by positivity) hy0, Int.toNat_natCast]
            have hrk' : r.toNat < 2 ^ kk := by
              have : (r.toNat : ℤ) < ((2 ^ kk : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hr0]; push_cast; exact hrk
              exact_mod_cast this
            have hck' : c.toNat < 2 ^ kk := by
              have : (c.toNat : ℤ) < ((2 ^ kk : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hc0]; push_cast; exact hck
              exact_mod_cast this
            rw [hpn, or_low2 _ _ _ _ hrk' hck']
            rw [← mod_eq h hins, eval_add, eval_const, e]
            push_cast
            rw [Int.toNat_of_nonneg hy0]
          · cases he
        · cases he
      · cases he
  · -- shl
    rename_i t
    split at he
    · rename_i n hn
      dsimp only at he
      split at he
      · rename_i hin; cases he
        simp only [Fn2.eval, eval_of_asConst hn, Option.some.injEq]
        rw [← mod_eq h hin, eval_scale]; ring_nf
      · cases he
    · cases he
  · -- shr
    rename_i t
    split at he
    · rename_i n hn
      rw [eval_of_asConst hn]
      simp only [Option.bind_eq_bind] at he
      rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
      simp only [Option.bind_some] at he
      have hxb := ival_sound h x
      split at he
      · rename_i hlo
        simp only [decide_eq_true_eq] at hlo
        split at he
        · rename_i hhi; cases he
          simp only [Fn2.eval, rdP_sound h hx, eval_nil, Option.some.injEq]
          rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp
        · split at he
          · rename_i hcond; cases he
            simp only [Bool.and_eq_true] at hcond
            simp only [Fn2.eval, rdP_sound h hx, Option.some.injEq]
            rw [eval_divBy a hcond.1, Int.mul_ediv_cancel_left _ (by positivity), mod_eq h hcond.2]
          · cases he
      · cases he
    · cases he
  · -- mulWide
    rename_i t
    split at he
    · cases he
    · rename_i hw
      simp only [Option.bind_eq_bind] at he
      rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
      rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
      simp only [Option.bind_some] at he
      split at he
      · rename_i hin; cases he
        simp only [Fn2.eval, hw, ↓reduceIte, rdP_sound h hx, rdP_sound h hy]
        rw [← eval_mul, mod_eq h hin]
      · cases he
  · -- setp
    rename_i c t
    simp only [Option.bind_eq_bind] at he
    rcases hx : rdP B t p with _ | x <;> rw [hx] at he; · cases he
    rcases hy : rdP B t q with _ | y <;> rw [hy] at he; · cases he
    simp only [Option.bind_some] at he
    rcases hc : cmpOf B c x y with _ | b <;> rw [hc] at he; · cases he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    have hr1 := rdP_sound h hx
    have hr2 := rdP_sound h hy
    simp only [ITy.read] at hr1 hr2
    have hcmp := cmpOf_sound h hc
    by_cases hs : t.basic = .s <;> simp only [hs, ↓reduceIte] at hr1 hr2 <;>
      simp only [Fn2.eval, hs, ↓reduceIte] <;> rw [hr1, hr2, hcmp] <;> cases b <;> simp [eval_const]
  · cases he

end Sol.Tc.Poly

namespace Sol.Tc.Poly

theorem evalIn_eq (env : Var → Option ℤ) (f : Fn1) (hf : ∀ w, f = .initCell w → False) (x : ℤ) :
    f.evalIn env x = f.eval x := by
  cases f <;> simp_all [Fn1.evalIn]

theorem pow_mono_int {n m : Nat} (h : n ≤ m) : (2:ℤ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h

theorem cvt_id {ss sd : Bool} {st dt dw : Width} {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x < 2 ^ (min st.bits (min dt.bits dw.bits) - 1)) :
    Fn1.eval (.cvt ss st sd dt dw) x = some x := by
  have hst : x < 2 ^ (st.bits - 1) := lt_of_lt_of_le h1 (pow_mono_int (by omega))
  have hdt : x < 2 ^ (dt.bits - 1) := lt_of_lt_of_le h1 (pow_mono_int (by omega))
  have hdw : x < 2 ^ (dw.bits - 1) := lt_of_lt_of_le h1 (pow_mono_int (by omega))
  have hst' : x < 2 ^ st.bits := lt_of_lt_of_le hst (pow_mono_int (by omega))
  have hdt' : x < 2 ^ dt.bits := lt_of_lt_of_le hdt (pow_mono_int (by omega))
  have hdw' : x < 2 ^ dw.bits := lt_of_lt_of_le hdw (pow_mono_int (by omega))
  have ts : ∀ w : Width, x < 2 ^ (w.bits - 1) → toSigned w x = x := by
    intro w hw; unfold toSigned; rw [if_neg (by omega)]
  have e1 : (if ss = true then toSigned st x else x) = x := by split <;> simp [ts st hst]
  have e2 : (if sd = true ∧ dw ≠ dt then toSigned dt x else x) = x := by split <;> simp [ts dt hdt]
  simp only [Fn1.eval]
  rw [Int.emod_eq_of_lt h0 hst', e1, Int.emod_eq_of_lt h0 hdt', e2, Int.emod_eq_of_lt h0 hdw']

theorem Good.weaken {C C' : Ctx} {env : Var → Option ℤ} {a : Nat → Int} (hg : Good C' env a)
    (hB : C.B = C'.B) (hv : ∀ v p, C.vmap v = some p → C'.vmap v = some p) : Good C env a :=
  ⟨hB ▸ hg.1, fun v p h => hg.2 v p (hv v p h)⟩

set_option maxHeartbeats 1000000 in
theorem pev_sound {C : Ctx} {env : Var → Option ℤ} {a : Nat → Int} (hg : Good C env a) :
    ∀ (t : SymTerm) {p : Poly}, pev C t = some p → t.eval env = some (eval a p)
  | .const z, p, h => by
    unfold pev at h; cases h; simp [SymTerm.eval]
  | .var v, p, h => hg.2 v p h
  | .app1 f x, p, h => by
    unfold pev at h
    rcases hx : pev C x with _ | px <;> simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
    · cases h
    have ihx := pev_sound hg x hx
    simp only [SymTerm.eval, ihx, Option.bind_eq_bind, Option.bind_some]
    rcases hc : asConst px with _ | c <;> simp only [hc] at h
    · split at h
      · rename_i ss st sd dt dw
        split at h
        · rename_i hin; cases h
          obtain ⟨h0, h1⟩ := nonneg_lt hg.1 hin
          rw [evalIn_eq env _ (by intro w hw; cases hw)]
          exact cvt_id h0 h1
        · cases h
      · cases h
    · rw [eval_of_asConst hc]
      split at h
      · cases h
      · rename_i hf
        rw [evalIn_eq env f hf]
        rcases he : f.eval c with _ | z <;> rw [he] at h
        · cases h
        · simp only [Option.map_some, Option.some.injEq] at h; subst h; simp
  | .app2 f x y, p, h => by
    unfold pev at h
    rcases hx : pev C x with _ | px <;> simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
    · cases h
    rcases hy : pev C y with _ | py <;> simp only [hy, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
    · cases h
    have ihx := pev_sound hg x hx
    have ihy := pev_sound hg y hy
    simp only [SymTerm.eval, ihx, ihy, Option.bind_eq_bind, Option.bind_some]
    rcases hc : asConst px with _ | c <;> rcases hd : asConst py with _ | d <;> simp only [hc, hd] at h
    · exact pev2_sound hg.1 h
    · exact pev2_sound hg.1 h
    · exact pev2_sound hg.1 h
    · rw [eval_of_asConst hc, eval_of_asConst hd]
      rcases he : f.eval c d with _ | z <;> rw [he] at h
      · cases h
      · simp only [Option.map_some, Option.some.injEq] at h; subst h; simp
  | .app3 f x y z, p, h => by
    by_cases hf : f = .selp
    · subst hf
      unfold pev at h
      rcases hx : pev C x with _ | px <;> simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
      · cases h
      have ihx := pev_sound hg x hx
      simp only [SymTerm.eval, ihx, Option.bind_eq_bind, Option.bind_some]
      rcases hc : asConst px with _ | k <;> simp only [hc] at h
      · cases h
      rw [eval_of_asConst hc]
      by_cases hk1 : k = 1
      · subst hk1; simp only [↓reduceIte] at h ⊢; exact pev_sound hg y h
      · have h' : pev C z = some p := by
          revert h; rcases k with _ | _ | _ | _ <;> simp_all
        simp only [hk1, ↓reduceIte]; exact pev_sound hg z h'
    · have hpev : pev C (.app3 f x y z) = (do
          let p ← pev C x
          let q ← pev C y
          let r ← pev C z
          match asConst p, asConst q, asConst r with
          | some u, some v, some w => (f.eval u v w).map const
          | _, _, _ => match f with
            | .madLo t =>
              let s := add (mul p q) r
              if inRange C.B t.width.bits s then some s else none
            | .madWide t =>
              if t.width = .w64 then none else
              match rdP C.B t p, rdP C.B t q with
              | some x, some y =>
                let s := add (mul x y) r
                if inRange C.B t.width.dbl.bits s then some s else none
              | _, _ => none
            | _ => none) := by
        cases f <;> first | (exact absurd rfl hf) | rfl
      have hev : (SymTerm.app3 f x y z).eval env =
          (do f.eval (← x.eval env) (← y.eval env) (← z.eval env)) := by
        cases f <;> first | (exact absurd rfl hf) | rfl
      rw [hpev] at h; rw [hev]
      rcases hx : pev C x with _ | px <;> simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
      · cases h
      rcases hy : pev C y with _ | py <;> simp only [hy, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
      · cases h
      rcases hz : pev C z with _ | pz <;> simp only [hz, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
      · cases h
      have ihx := pev_sound hg x hx
      have ihy := pev_sound hg y hy
      have ihz := pev_sound hg z hz
      simp only [ihx, ihy, ihz, Option.bind_eq_bind, Option.bind_some]
      rcases hu : asConst px with _ | u <;> rcases hv : asConst py with _ | v <;>
        rcases hw : asConst pz with _ | w <;> simp only [hu, hv, hw] at h
      case some.some.some =>
        rw [eval_of_asConst hu, eval_of_asConst hv, eval_of_asConst hw]
        rcases he : f.eval u v w with _ | r <;> rw [he] at h
        · cases h
        · simp only [Option.map_some, Option.some.injEq] at h; subst h; simp
      all_goals
        cases f with
        | madLo t =>
          simp only at h
          split at h
          · rename_i hin; cases h
            simp only [Fn3.eval]; rw [← mod_eq hg.1 hin]; simp
          · cases h
        | madWide t =>
          simp only at h
          split at h
          · cases h
          · rename_i hw
            rcases hxx : rdP C.B t px with _ | xx <;> rcases hyy : rdP C.B t py with _ | yy <;>
              simp only [hxx, hyy, reduceCtorEq] at h
            split at h
            · rename_i hin; cases h
              simp only [Fn3.eval, hw, ↓reduceIte, rdP_sound hg.1 hxx, rdP_sound hg.1 hyy]
              rw [← mod_eq hg.1 hin]; simp
            · cases h
        | _ => simp at h
  | .unknown, p, h => by unfold pev at h; cases h

end Sol.Tc.Poly
