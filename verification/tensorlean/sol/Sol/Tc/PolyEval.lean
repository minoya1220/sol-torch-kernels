import Sol.Tc.Poly

/-! # A term's value as a polynomial in launch symbols

`pev C t` gives term `t`'s integer value as a polynomial in the symbols `a i` (`0 ≤ a i ≤ C.B i`),
where each variable that `C.vmap` lists has that polynomial's value. Integer operations whose
operands and result stay within the type's range, by the polynomials' bounds (`ival`), are exact;
a shift right of a multiple of `2^k`, a mask that clears only low bits a multiple of `2^k` has
clear, and an `or` of a multiple of `2^k` with a value below `2^k` are their polynomial's; a
comparison whose operands' difference has a known sign is a constant; operations on constants
fold. Anything else is `none`. `pev_sound`: under such an assignment, `t.eval` is the polynomial's
value. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.Tc.Poly

structure Ctx where
  vmap : Var → Option Poly
  B : Nat → Nat

/-- An integer assignment and symbol values that agree with `C`. -/
def Good (C : Ctx) (env : Var → Option ℤ) (a : Nat → Int) : Prop :=
  InB C.B a ∧ ∀ v p, C.vmap v = some p → env v = some (eval a p)

/-- `t.read` keeps the polynomial's value. -/
def rdOk (B : Nat → Nat) (t : ITy) (p : Poly) : Bool :=
  t.basic != .s || (decide (0 ≤ (ival B p).1) && decide ((ival B p).2 < 2 ^ (t.width.bits - 1)))

/-- The value lies in `[0, 2^n)`. -/
def inRange (B : Nat → Nat) (n : Nat) (p : Poly) : Bool :=
  decide (0 ≤ (ival B p).1) && decide ((ival B p).2 < 2 ^ n)

theorem read_eq {B : Nat → Nat} {a : Nat → Int} (h : InB B a) {t : ITy} {p : Poly}
    (hr : rdOk B t p = true) : t.read (eval a p) = eval a p := by
  unfold ITy.read
  split
  · rename_i hs
    simp only [rdOk, hs, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hb := ival_sound h p
    unfold toSigned
    rw [if_neg (by omega)]
  · rfl

theorem mod_eq {B : Nat → Nat} {a : Nat → Int} (h : InB B a) {n : Nat} {p : Poly}
    (hr : inRange B n p = true) : eval a p % 2 ^ n = eval a p := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hb := ival_sound h p
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem nonneg_lt {B : Nat → Nat} {a : Nat → Int} (h : InB B a) {n : Nat} {p : Poly}
    (hr : inRange B n p = true) : 0 ≤ eval a p ∧ eval a p < 2 ^ n := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hb := ival_sound h p
  exact ⟨by omega, by omega⟩

/-! ## Bit facts -/

theorem and_high_mask (x k w : Nat) (hk : k ≤ w) (hx : x < 2 ^ w) (hd : 2 ^ k ∣ x) :
    x &&& (2 ^ w - 2 ^ k) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · obtain ⟨y, rfl⟩ := hd
    have : (2 ^ k * y).testBit i = false := by
      rw [mul_comm, Nat.testBit_mul_two_pow]; simp [hi]
    simp [this]
  · by_cases hiw : i < w
    · have hm : (2 ^ w - 2 ^ k).testBit i = true := by
        have e : 2 ^ w - 2 ^ k = (2 ^ (w - k) - 1) * 2 ^ k := by
          rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
        rw [e, Nat.testBit_mul_two_pow]
        simp only [show k ≤ i by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]; simp; omega
      simp [hm]
    · have : x.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [this]

theorem or_low (y z k : Nat) (hz : z < 2 ^ k) : (2 ^ k * y) ||| z = 2 ^ k * y + z := by
  have := Nat.shiftLeft_add_eq_or_of_lt hz y
  rw [Nat.shiftLeft_eq, mul_comm] at this
  exact this.symm

theorem or_low2 (y r c k : Nat) (hr : r < 2 ^ k) (hc : c < 2 ^ k) :
    (2 ^ k * y + r) ||| c = 2 ^ k * y + (r ||| c) := by
  rw [← or_low y r k hr, Nat.or_assoc, or_low y (r ||| c) k (Nat.or_lt_two_pow hr hc)]

/-- `k` with `x = 2 ^ k`, if any. -/
def log2Exact (x : Nat) : Option Nat := if 2 ^ Nat.log2 x = x then some (Nat.log2 x) else none

theorem log2Exact_eq {x k : Nat} (h : log2Exact x = some k) : 2 ^ k = x := by
  unfold log2Exact at h; split at h
  · cases h; assumption
  · cases h

/-- The least `k` with `x < 2 ^ k`. -/
def bitLen (x : Int) : Nat := Nat.log2 x.toNat + 1

theorem lt_bitLen (x : Int) : x < 2 ^ bitLen x := by
  unfold bitLen
  have := Nat.lt_log2_self (n := x.toNat)
  have h2 : ((x.toNat : Nat) : Int) < ((2 ^ (Nat.log2 x.toNat + 1) : Nat) : Int) := by exact_mod_cast this
  push_cast at h2
  omega

theorem cmp_shift (c : Cmp) (x y : ℤ) : c.eval x y = c.eval 0 (y - x) := by
  cases c <;> simp [Cmp.eval] <;> omega

theorem cmp_pos (c : Cmp) {d : ℤ} (h : 0 < d) : c.eval 0 d = c.eval (0 : ℤ) 1 := by
  cases c <;> simp [Cmp.eval] <;> omega

theorem cmp_neg (c : Cmp) {d : ℤ} (h : d < 0) : c.eval 0 d = c.eval (0 : ℤ) (-1) := by
  cases c <;> simp [Cmp.eval] <;> omega

/-! ## The evaluator -/

/-- The constant coefficient, and the rest. -/
def constOf : Poly → Int
  | ([], c) :: _ => c
  | _ => 0
def dropConst : Poly → Poly
  | ([], _) :: r => r
  | p => p

theorem eval_constOf (a : Nat → Int) (p : Poly) : eval a p = constOf p + eval a (dropConst p) := by
  match p with
  | [] => simp [constOf, dropConst]
  | ([], c) :: r => simp [constOf, dropConst]
  | (i :: m, c) :: r => simp [constOf, dropConst]

/-- A comparison's value from the sign of `q - p`. -/
def cmpOf (B : Nat → Nat) (c : Cmp) (p q : Poly) : Option Bool :=
  let iv := ival B (sub q p)
  if 0 < iv.1 then some (c.eval (0 : ℤ) 1)
  else if iv.2 < 0 then some (c.eval (0 : ℤ) (-1))
  else if iv.1 = 0 ∧ iv.2 = 0 then some (c.eval (0 : ℤ) 0)
  else none

/-- A polynomial for `t.read` of the value: a constant read signed, or a value below `2^(w-1)`. -/
def rdP (B : Nat → Nat) (t : ITy) (p : Poly) : Option Poly :=
  if t.basic = .s then
    match asConst p with
    | some c => some (const (toSigned t.width c))
    | none => if inRange B (t.width.bits - 1) p then some p else none
  else some p

/-- A binary integer operation on polynomials not both constant. -/
def pev2 (B : Nat → Nat) (f : Fn2) (p q : Poly) : Option Poly :=
  match f with
  | .ibin .add t => do
    let x ← rdP B t p; let y ← rdP B t q
    let r := add x y
    if inRange B t.width.bits r then some r else none
  | .ibin .sub t => do
    let x ← rdP B t p; let y ← rdP B t q
    let r := sub x y
    if inRange B t.width.bits r then some r else none
  | .ibin .mulLo t => do
    let x ← rdP B t p; let y ← rdP B t q
    let r := mul x y
    if inRange B t.width.bits r then some r else none
  | .ibin .div t => do
    let x ← rdP B t p; let y ← rdP B t q
    let c ← asConst y
    if 0 < c && decide (0 ≤ (ival B x).1) && allDvd c x && inRange B t.width.bits (divBy c x) then
      some (divBy c x) else none
  | .ibin .rem t => do
    let x ← rdP B t p; let y ← rdP B t q
    let c ← asConst y
    if 0 < c && decide (0 ≤ (ival B x).1) && allDvd c x then some [] else none
  | .ibin .and t =>
    match asConst q with
    | some c =>
      match log2Exact (2 ^ t.width.bits - bitsOf t.width c) with
      | some k =>
        if k ≤ t.width.bits && allDvd (2 ^ k) p && inRange B t.width.bits p then some p else none
      | none => none
    | none => none
  | .ibin .or t =>
    let k := bitLen (ival B q).2
    if allDvd (2 ^ k) p && inRange B t.width.bits p && inRange B k q &&
        inRange B t.width.bits (add p q) then some (add p q) else
    match asConst q with
    | some c =>
      let r := constOf p
      let h := dropConst p
      let k := bitLen (max r c)
      if allDvd (2 ^ k) h && decide (0 ≤ r) && decide (0 ≤ c) && decide (c < 2 ^ t.width.bits) &&
          inRange B t.width.bits p then
        let s := add h (const ((r.toNat ||| c.toNat : Nat) : Int))
        if inRange B t.width.bits s then some s else none
      else none
    | none => none
  | .shl t =>
    match asConst q with
    | some n =>
      let r := scale (2 ^ min n.toNat t.width.bits) p
      if inRange B t.width.bits r then some r else none
    | none => none
  | .shr t =>
    match asConst q with
    | some n => do
      let m := min n.toNat t.width.bits
      let x ← rdP B t p
      if decide (0 ≤ (ival B x).1) then
        if (ival B x).2 < 2 ^ m then some []
        else if allDvd (2 ^ m) x && inRange B t.width.bits (divBy (2 ^ m) x) then some (divBy (2 ^ m) x)
        else none
      else none
    | none => none
  | .mulWide t =>
    if t.width = .w64 then none else do
    let x ← rdP B t p; let y ← rdP B t q
    let r := mul x y
    if inRange B t.width.dbl.bits r then some r else none
  | .setp c t => do
    let x ← rdP B t p; let y ← rdP B t q
    (cmpOf B c x y).map fun b => const (if b then 1 else 0)
  | _ => none

def pev (C : Ctx) : SymTerm → Option Poly
  | .const z => some (const z)
  | .var v => C.vmap v
  | .app1 f a => do
    let p ← pev C a
    match asConst p with
    | some x => match f with
      | .initCell _ => none
      | _ => (f.eval x).map const
    | none => match f with
      | .cvt _ st _ dt dw =>
        if inRange C.B (min st.bits (min dt.bits dw.bits) - 1) p then some p else none
      | _ => none
  | .app2 f a b => do
    let p ← pev C a
    let q ← pev C b
    match asConst p, asConst q with
    | some x, some y => (f.eval x y).map const
    | _, _ => pev2 C.B f p q
  | .app3 .selp c a b => do
    let pc ← pev C c
    match asConst pc with
    | some 1 => pev C a
    | some _ => pev C b
    | none => none
  | .app3 f a b c => do
    let p ← pev C a
    let q ← pev C b
    let r ← pev C c
    match asConst p, asConst q, asConst r with
    | some x, some y, some z => (f.eval x y z).map const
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
      | _ => none
  | .unknown => none

end Sol.Tc.Poly
