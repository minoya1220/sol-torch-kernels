import Sol.IntEval
import Mathlib.Tactic.IntervalCases

/-!
# The values of a kernel's integer terms

The command `node_values` (at the end of this file) finds the value of every address and test that
`record_paths` named, and proves each one with the tactic `node`.

`node [e₁, …]` proves `n.eval env = some v` for a node `n` whose operands' values are `e₁, …` (values of
constants and variables are found without help). It unfolds the node once, applies the rule for its
operation, and leaves the bounds that rule out wrap-around to `omega`, which reads them from the
context. So a proof states only the facts it needs and the operands' lemmas.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.IntEval

theorem eval_selp0 {env : Var → Option ℤ} {a b c : SymTerm} {z : ℤ} (hc : c.eval env = some 0)
    (hb : b.eval env = some z) : (SymTerm.app3 .selp c a b).eval env = some z := by
  simp [SymTerm.eval, hc, hb]

theorem eval_var' {env : Var → Option ℤ} {z : ℤ} (v : Var) (h : env v = some z) :
    (SymTerm.var v).eval env = some z := h

/-- A product, in whatever form `z` states it. -/
theorem ev_mulLo' {t : ITy} {x y z : ℤ} (hz : x * y = z) (hx : Half t.width x) (hy : Half t.width y) (h : Half t.width z) :
    Fn2.eval (.ibin .mulLo t) x y = some z := by subst hz; exact ev_mulLo hx hy h

/-- Widening to 64 bits, signed or not. -/
theorem ev_cvt64 {s d : Bool} {x : ℤ} (hx : Half .w32 x) : Fn1.eval (.cvt s .w32 d .w64 .w64) x = some x := by
  have : Half .w64 x := ⟨hx.1, by have := hx.2; simp only [Width.bits] at *; omega⟩
  cases s <;> cases d <;> simp [Fn1.eval, emod_full hx, toSigned_half hx, emod_full this]

theorem ev_shl' {t : ITy} {x c : ℤ} (hc : 0 ≤ c) (hk : c ≤ t.width.bits) (h : Half t.width (x * 2 ^ c.toNat)) :
    Fn2.eval (.shl t) x c = some (x * 2 ^ c.toNat) := by
  have := ev_shl (t := t) (x := x) c.toNat (by omega) h
  rwa [Int.toNat_of_nonneg hc] at this

theorem ev_shr' {t : ITy} {x c : ℤ} (hc : 0 ≤ c) (hk : c ≤ t.width.bits) (hx : Half t.width x) :
    Fn2.eval (.shr t) x c = some (x / 2 ^ c.toNat) := by
  have := ev_shr (t := t) (x := x) c.toNat (by omega) hx
  rwa [Int.toNat_of_nonneg hc] at this

/-- Masking with `2^64 - 2^k` rounds down to a multiple of `2^k`. -/
theorem ev_round {x c : ℤ} (k : ℕ) (hk : k ≤ 64) (hc : c = 2 ^ 64 - 2 ^ k) (hx : Full .w64 x) :
    Fn2.eval (.ibin .and ⟨.b, .w64⟩) x c = some (x / 2 ^ k * 2 ^ k) := by
  have hk1 : (2 : ℤ) ^ k ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hk
  have hk0 : (0 : ℤ) < 2 ^ k := by positivity
  have hcf : Full .w64 c := by subst hc; exact ⟨by omega, by simp only [Width.bits]; omega⟩
  rw [ev_and_b hx hcf]
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  have hx2 : x < 2 ^ 64 := by have := hx.2; simp only [Width.bits] at this; exact_mod_cast this
  have hcn : c.toNat = 2 ^ k * (2 ^ (64 - k) - 1) := by
    have h1 : (2 : ℕ) ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℕ) ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
    rw [Nat.mul_sub, h1, mul_one, hc, show (2 : ℤ) ^ 64 - 2 ^ k = ((2 ^ 64 - 2 ^ k : ℕ) : ℤ) by
      rw [Nat.cast_sub h2]; norm_num, Int.toNat_natCast]
  have key : x &&& (2 ^ k * (2 ^ (64 - k) - 1)) = x / 2 ^ k * 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mul_two_pow,
      Nat.testBit_div_two_pow]
    by_cases hi : k ≤ i
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hi2 : i - k < 64 - k
      · simp [hi2, show i - k + k = i by omega]
      · have : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hi2, this, show i - k + k = i by omega]
    · simp [hi]
  rw [Int.toNat_natCast, hcn, key]
  push_cast; rfl

/-- Masking a multiple of `2 ^ k` with a number below `2 ^ k` gives 0. -/
theorem ev_low (k : ℕ) {x c : ℤ} (hk : k ≤ 32) (hc : 0 ≤ c ∧ c < 2 ^ k) (hx : Full .w64 x) (h : x % 2 ^ k = 0) :
    Fn2.eval (.ibin .and ⟨.b, .w64⟩) x c = some 0 := by
  have hp : (2 : ℤ) ^ k ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) hk
  rw [ev_and_b hx ⟨hc.1, by simp only [Width.bits]; omega⟩]
  have h0 : x.toNat % 2 ^ k = 0 := by
    have : ((x.toNat % 2 ^ k : ℕ) : ℤ) = 0 := by
      push_cast; rw [Int.toNat_of_nonneg hx.1]; exact h
    exact_mod_cast this
  have h1 : (x.toNat &&& c.toNat) % 2 ^ k = 0 := by rw [Nat.and_mod_two_pow, h0, Nat.zero_and]
  have h2 : x.toNat &&& c.toNat ≤ c.toNat := Nat.and_le_right
  have h3 : c.toNat < 2 ^ k := by
    have : (c.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by push_cast; rw [Int.toNat_of_nonneg hc.1]; exact hc.2
    exact_mod_cast this
  rw [Nat.mod_eq_of_lt (h2.trans_lt h3)] at h1
  simp [h1]

/-- `x < -j` is false for `0 ≤ x`: the compiler's no-wrap test before `x + j`. -/
theorem ev_ltneg {x c : ℤ} (hx : Half .w64 x) (hc : 2 ^ 63 ≤ c ∧ c < 2 ^ 64) :
    Fn2.eval (.setp .lt ⟨.s, .w64⟩) x c = some 0 := by
  simp only [Fn2.eval, ↓reduceIte]
  rw [toSigned_half hx]
  have : toSigned .w64 c = c - 2 ^ 64 := by
    unfold toSigned
    rw [ite_eq_left (by simp only [Width.bits]; omega)]; simp only [Width.bits]
  rw [this]
  have := hx.1
  simp [Cmp.eval]; omega

/-! ## The start that all elementwise kernels share

Thread `tid` of CTA `cx` handles item `t = 256 cx + tid`; `W` items make a row, so its row is `t / W` and its
place in the row `t % W`. The compiler reads `W` through a mask and a maximum with 1, and corrects the
quotient for negative operands, which never happens here. -/

/-- `t`, `W` as the kernel computes them. -/
def tT : SymTerm := .app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 8)) (.var .tid)
def wT (off : Nat) : SymTerm :=
  .app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.param off .w32)) (.const 2147483647)) (.const 1)
/-- The quotient, the product and the remainder of `t` by `W`, and the corrected quotient. -/
def qT (off : Nat) : SymTerm := .app2 (.ibin .div ⟨.s, .w32⟩) tT (wT off)
def qwT (off : Nat) : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (qT off) (wT off)
def rT (off : Nat) : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) tT (qwT off)
def q'T (off : Nat) : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (qT off) (.app3 .selp
  (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (wT off) tT) (.const 0))
    (.app2 (.setp .ne ⟨.b, .w32⟩) tT (qwT off))) (.const 4294967295) (.const 0))

section
variable {env : Var → Option ℤ} {cx tid W : ℤ} {off : Nat}

theorem tT_eval (h1 : env (.sreg .ctaidX) = some cx) (h2 : env .tid = some tid) (h0 : 0 ≤ cx) (h3 : 0 ≤ tid)
    (h4 : tid < 256) (h5 : 256 * cx + tid < 2 ^ 31) : tT.eval env = some (256 * cx + tid) := by
  have e : (SymTerm.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 8)).eval env = some (256 * cx) := by
    rw [eval_app2 ((eval_var _).trans h1) (eval_const _)]
    exact (ev_shl' (by norm_num) (by simp only [Width.bits]; norm_num)
      (show Half .w32 (cx * 2 ^ 8) from ⟨by omega, by simp only [Width.bits]; omega⟩)).trans
      (congrArg some (by norm_num; ring))
  rw [tT, eval_app2 e ((eval_var _).trans h2)]
  simp only [Fn2.eval, IBin.eval, ITy.read, show ¬ (Basic.b = Basic.s) by decide, ↓reduceIte, Option.map_some,
    bitsOf_full (w := .w32) (x := 256 * cx) ⟨by omega, by simp only [Width.bits]; omega⟩,
    bitsOf_full (w := .w32) (x := tid) ⟨by omega, by simp only [Width.bits]; omega⟩]
  have hor : (256 * cx).toNat ||| tid.toNat = 256 * cx.toNat + tid.toNat := by
    rw [show (256 * cx).toNat = 256 * cx.toNat by omega]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 8) (by omega) cx.toNat).symm
  rw [hor, Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; omega)]
  congr 1; omega

theorem wT_eval (h1 : env (.param off .w32) = some W) (h : 1 ≤ W) (h' : W < 2 ^ 31) : (wT off).eval env = some W := by
  have hW : Full .w32 W := ⟨by omega, by simp only [Width.bits]; omega⟩
  have e : (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.param off .w32)) (.const 2147483647)).eval env = some W := by
    rw [eval_app2 ((eval_var _).trans h1) (eval_const _), ev_and_b hW ⟨by norm_num, by simp only [Width.bits]; norm_num⟩,
      show (2147483647 : ℤ).toNat = 2 ^ 31 - 1 from rfl, nat_and_mask_low (by omega), Int.toNat_of_nonneg (by omega)]
  have hh : Half .w32 W := ⟨by omega, by simp only [Width.bits]; omega⟩
  rw [wT, eval_app2 e (eval_const _)]
  simp only [Fn2.eval, IBin.eval, Option.map_some]
  rw [read_half hh, read_half ⟨by norm_num, by simp only [Width.bits]; norm_num⟩, max_eq_left (by omega), emod_full hh]

theorem mul_mod_zero (q : ℤ) {x k : ℤ} (h : x % k = 0) : (q * x) % k = 0 :=
  Int.emod_eq_zero_of_dvd ((Int.dvd_of_emod_eq_zero h).mul_left q)

/-- The facts about row `t / W` and place `t % W` that the bounds below need. -/
theorem divFacts {t W : ℤ} (ht : 0 ≤ t) (hW : 1 ≤ W) :
    0 ≤ t / W ∧ t / W * W ≤ t ∧ t = t / W * W + t % W ∧ 0 ≤ t % W ∧ t % W < W ∧ t / W ≤ t ∧ 0 ≤ t ∧ 0 ≤ t / W * W :=
  have q0 : 0 ≤ t / W := Int.ediv_nonneg ht (by omega)
  ⟨q0, Int.ediv_mul_le _ (by omega), by have := Int.emod_add_ediv_mul t W; linarith, Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega), Int.ediv_le_self _ ht, ht, Int.mul_nonneg q0 (by omega)⟩

theorem row_eval {t : ℤ} (e1 : tT.eval env = some t) (e2 : (wT off).eval env = some W) (ht : 0 ≤ t) (ht' : t < 2 ^ 31)
    (h : 1 ≤ W) (h' : W < 2 ^ 31) : (qT off).eval env = some (t / W) ∧ (qwT off).eval env = some (t / W * W) ∧
      (rT off).eval env = some (t % W) ∧ (q'T off).eval env = some (t / W) := by
  have hd := divFacts ht h
  have hh : ∀ {x : ℤ}, 0 ≤ x → x < 2 ^ 31 → Half .w32 x := fun a b => ⟨a, by simp only [Width.bits]; omega⟩
  have hf : ∀ {x : ℤ}, 0 ≤ x → x < 2 ^ 31 → Full .w32 x := fun a b => ⟨a, by simp only [Width.bits]; omega⟩
  have q : (qT off).eval env = some (t / W) :=
    (eval_app2 e1 e2).trans (ev_div (hh ht ht') (hh (by omega) h') h)
  have qw : (qwT off).eval env = some (t / W * W) :=
    (eval_app2 q e2).trans (ev_mulLo (hh hd.1 (by omega)) (hh (by omega) h') (hh (by omega) (by omega)))
  refine ⟨q, qw, ?_, ?_⟩
  · exact (eval_app2 e1 qw).trans ((ev_sub (hh ht ht') (hh (by omega) (by omega)) (hh (by omega) (by omega))).trans
      (congrArg some (by omega)))
  · have x : (SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) (wT off) tT).eval env = some ((W.toNat ^^^ t.toNat : ℕ) : ℤ) := by
      have hx : ((W.toNat ^^^ t.toNat : ℕ) : ℤ) < 2 ^ 31 := by
        exact_mod_cast Nat.xor_lt_two_pow (n := 31) (x := W.toNat) (y := t.toNat) (by omega) (by omega)
      rw [eval_app2 e2 e1, ev_xor_b (hf (by omega) h') (hf ht ht'),
        Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; omega)]
    have s1 : (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (wT off) tT) (.const 0)).eval env = some 0 := by
      rw [eval_app2 x (eval_const _), ev_setp (hh (by positivity) (by
        exact_mod_cast Nat.xor_lt_two_pow (n := 31) (x := W.toNat) (y := t.toNat) (by omega) (by omega)))
        (hh le_rfl (by norm_num))]
      simp [Cmp.eval]
    have s2 : ∃ v, (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) tT (qwT off)).eval env = some v := ⟨_, eval_app2 e1 qw⟩
    obtain ⟨v, s2⟩ := s2
    have s3 : (SymTerm.app3 .selp (.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (wT off) tT) (.const 0)) (.app2 (.setp .ne ⟨.b, .w32⟩) tT (qwT off))) (.const 4294967295) (.const 0)).eval env = some 0 := by
      have : (SymTerm.app2 (.pbin .and) (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (wT off) tT) (.const 0))
          (.app2 (.setp .ne ⟨.b, .w32⟩) tT (qwT off))).eval env = some 0 := by
        rw [eval_app2 s1 s2]; simp [Fn2.eval]
      exact eval_selp0 this (eval_const _)
    exact (eval_app2 q s3).trans ((ev_add (hh hd.1 (by omega)) (hh le_rfl (by norm_num)) (hh (by omega) (by omega))).trans
      (congrArg some (by omega)))

end

/-- A thread with a window: thread `t = 256 cx + tid` handles window `r = t % W` of row `q = t / W`, there are
`T` windows, and rows have `n` elements. -/
def ThreadOk (cx tid q r n W T : ℤ) : Prop :=
  0 ≤ cx ∧ 0 ≤ tid ∧ tid < 256 ∧ 256 * cx + tid < 2 ^ 31 ∧ 256 * cx + tid < T ∧ T < 2 ^ 31 ∧ 1 ≤ W ∧ 8 * W < 2 ^ 31 ∧
    0 ≤ n ∧ n < 2 ^ 31 ∧ q = (256 * cx + tid) / W ∧ r = (256 * cx + tid) % W ∧ 0 ≤ q ∧ q ≤ 256 * cx + tid ∧
    0 ≤ r ∧ r < W

/-- Row `q` of an array at `x` with rows `s` elements of `e` bytes apart, for up to `Q` rows: the row's `span`
bytes don't wrap, and it starts at a multiple of `al`. -/
def RowOk (x e q Q s span al : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ s ∧ s < 2 ^ 31 ∧ 0 ≤ q * s ∧ q * s ≤ Q * s ∧ Q * s < 2 ^ 31 ∧ x + e * (Q * s) + span + 64 < 2 ^ 62 ∧
    (x + e * (q * s)) % al = 0

theorem ThreadOk.of {cx tid n W T : ℤ} (h0 : 0 ≤ cx) (h1 : 0 ≤ tid) (h2 : tid < 256) (h3 : 256 * cx + tid < 2 ^ 31)
    (h4 : 256 * cx + tid < T) (h5 : T < 2 ^ 31) (h6 : 1 ≤ W) (h7 : 8 * W < 2 ^ 31) (h8 : 0 ≤ n) (h9 : n < 2 ^ 31) :
    ThreadOk cx tid ((256 * cx + tid) / W) ((256 * cx + tid) % W) n W T :=
  have hd := divFacts (by omega : 0 ≤ 256 * cx + tid) h6
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, rfl, hd.1, hd.2.2.2.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩

/-- Row offsets are nonnegative. -/
theorem qle {T W s : ℤ} (hW : 1 ≤ W) (hT : 0 ≤ T) (hs : 0 ≤ s) : 0 ≤ T / W * s :=
  mul_nonneg (Int.ediv_nonneg hT (by omega)) hs

theorem RowOk.of {t x e T W s span al k : ℤ} (hW : 1 ≤ W) (ht : 0 ≤ t) (htT : t < T) (hx : 0 ≤ x) (hs : 0 ≤ s) (hs1 : s < 2 ^ 31)
    (hq : T / W * s < 2 ^ 31) (hend : x + e * (T / W * s) + span + 64 < 2 ^ 62) (hx' : x % al = 0) (hs' : s % k = 0)
    (h : (e * k) % al = 0) : RowOk x e (t / W) (T / W) s span al := by
  refine ⟨hx, hs, hs1, mul_nonneg (Int.ediv_nonneg ht (by omega)) hs,
    mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by omega) htT.le) hs, hq, hend, ?_⟩
  obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero hx'
  obtain ⟨v, rfl⟩ := Int.dvd_of_emod_eq_zero hs'
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h
  exact Int.emod_eq_zero_of_dvd ⟨u + w * (t / W * v), by linear_combination (t / W * v) * hw⟩

/-- Window `r` of `W` in a row whose elements are `s` apart. -/
def StepOk (r W s : ℤ) : Prop := 0 ≤ s ∧ s < 2 ^ 31 ∧ 0 ≤ r * s ∧ r * s + s ≤ W * s

theorem StepOk.of {t W s : ℤ} (hW : 1 ≤ W) (ht : 0 ≤ t) (hs : 0 ≤ s) (hs1 : s < 2 ^ 31) : StepOk (t % W) W s :=
  have h1 := Int.emod_lt_of_pos t (by omega : 0 < W)
  ⟨hs, hs1, mul_nonneg (Int.emod_nonneg _ (by omega)) hs, by
    have := mul_le_mul_of_nonneg_right (by omega : t % W + 1 ≤ W) hs; linarith⟩

/-- `t`, `r` and `q` as the kernel computes them. -/
theorem ThreadOk.eval {env : Var → Option ℤ} {cx tid q r n W T : ℤ} (h : ThreadOk cx tid q r n W T) (off : ℕ)
    (h1 : env (.sreg .ctaidX) = some cx) (h2 : env .tid = some tid) (h3 : env (.param off .w32) = some W) :
    tT.eval env = some (256 * cx + tid) ∧ (rT off).eval env = some r ∧ (q'T off).eval env = some q := by
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8, -, -, rfl, rfl, -⟩ := h
  have e := tT_eval h1 h2 a1 a2 a3 a4
  have := row_eval e (wT_eval h3 a7 (by omega)) (by omega) a4 a7 (by omega)
  exact ⟨e, this.2.2⟩


macro "node_bnd" : tactic => `(tactic| first
  | exact ⟨by omega, by simp only [Width.bits]; omega⟩
  | exact ⟨by norm_num, by simp only [Width.bits]; norm_num⟩
  | exact ⟨by norm_num; omega, by simp only [Width.bits]; norm_num; omega⟩)

macro "node_eq" : tactic => `(tactic| first
  | rfl | omega | (norm_num; done) | (norm_num; omega) | ring | (norm_num; ring))

section
open Lean Elab Tactic Meta

/-- `node h [e₁, …]` proves `n.eval env = some v` from the values `e₁, …` of the node's operands. The value
of an operand `n52` that the list leaves out is the theorem `e52 h`. -/
elab "node " h:ident "[" es:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, l, r) := t.eq? | throwError "node: the goal is not an equation"
  let open_ (a : Expr) : MetaM Expr := do return (← unfoldDefinition? a).getD a
  -- the values given for the operands, by the operand's name
  let vals ← es.getElems.mapM fun e => do
    let v ← Term.withSynthesize <| Term.elabTerm e none
    let some (_, l', _) := (← instantiateMVars (← inferType v)).eq? | throwErrorAt e "node: not a value"
    return (l'.appArg!, e)
  let n ← open_ l.appArg!
  replaceMainGoal [← g.change (← mkEq (mkApp l.appFn! n) r)]
  let val (a : Expr) : TacticM Term := do
    let hd := (← open_ a).getAppFn
    if hd.isConstOf ``SymTerm.const then return ← `(eval_const _)
    if hd.isConstOf ``SymTerm.var then
      -- the variable's value, read off the environment
      let x := (← whnf (mkApp l.appFn!.appArg! (← open_ a).appArg!)).appArg!
      let x' ← whnf x
      let x := if x'.isFVar then x' else x
      return ← `(eval_var' (z := $(← Term.exprToSyntax x)) _ rfl)
    match vals.find? (·.1 == a), a.constName? with
    | some (_, e), _ => return ⟨e⟩
    | none, some (.str _ n) => `($(mkIdent (.mkSimple ("e" ++ n.drop 1))) $h)
    | _, _ => throwError "node: no value given for {a}"
  let f := n.getAppArgs[0]!
  let ev ← if n.isAppOfArity ``SymTerm.app2 3 then
      `(tactic| refine (eval_app2 $(← val n.getAppArgs[1]!) $(← val n.getAppArgs[2]!)).trans ?_)
    else if n.isAppOfArity ``SymTerm.app1 2 then
      `(tactic| refine (eval_app1 $(← val n.getAppArgs[1]!) (by decide)).trans ?_)
    else throwError "node: {n} is not an operation on two or one operands"
  evalTactic ev
  let op := f.getAppFn.constName!
  let ib := if op == ``Fn2.ibin then f.getAppArgs[0]!.getAppFn.constName! else .anonymous
  -- the last operand, if it is a constant
  let c ← open_ n.appArg!
  let lit := if c.isAppOf ``SymTerm.const then c.appArg!.int?.getD 0 else 0
  if op == ``Fn2.setp then
    if lit ≥ 2 ^ 63 then evalTactic (← `(tactic| exact ev_ltneg (by node_bnd) (by norm_num)))
    else evalTactic (← `(tactic| (refine (ev_setp (by node_bnd) (by node_bnd)).trans (congrArg some ?_)
                                  simp only [Cmp.eval, decide_eq_true_eq, ne_eq, gt_iff_lt, ge_iff_le]
                                  all_goals first | rfl | omega | (simp; done) | (split_ifs <;> first | rfl | omega | (simp; done)))))
  else if op == ``Fn2.pbin then evalTactic (← `(tactic| (split_ifs <;> simp [Fn2.eval])))
  else if ib == ``IBin.and then
    if lit < 16 then
      let k := Syntax.mkNumLit (toString (lit.toNat.log2 + 1))
      evalTactic (← `(tactic| exact ev_low $k (by norm_num) (by norm_num) (by node_bnd) (by norm_num; omega)))
    else
      let k := Syntax.mkNumLit (toString (2 ^ 64 - lit.toNat).log2)
      evalTactic (← `(tactic| exact (ev_round $k (by norm_num) (by norm_num) (by node_bnd)).trans (congrArg some (by norm_num; omega))))
  else if ib == ``IBin.mulLo then
    evalTactic (← `(tactic| exact ev_mulLo' (by ring) (by node_bnd) (by node_bnd) (by node_bnd)))
  else
    let rule ← if op == ``Fn2.shl then
        `(ev_shl' (by norm_num) (by simp only [Width.bits]; norm_num) (by (try simp only [Int.reduceToNat, Int.reducePow]) <;> node_bnd))
      else if op == ``Fn2.shr then `(ev_shr' (by norm_num) (by simp only [Width.bits]; norm_num) (by node_bnd))
      else if op == ``Fn2.mulWide then `(ev_mulWide32 rfl (by node_bnd) (by node_bnd) (by node_bnd))
      else if op == ``Fn1.cvt then `(ev_cvt64 (by node_bnd))
      else if ib == ``IBin.add then `(ev_add (by node_bnd) (by node_bnd) (by node_bnd))
      else if ib == ``IBin.sub then `(ev_sub (by node_bnd) (by node_bnd) (by node_bnd))
      else if ib == ``IBin.div then `(ev_div (by node_bnd) (by node_bnd) (by omega))
      else throwError "node: no rule for {f}"
    evalTactic (← `(tactic| exact ($rule).trans (congrArg some (by (try simp only [Int.reduceToNat, Int.reducePow]) <;> node_eq))))

/-- `value h` closes `x.eval env = some ?v` where `x` computes to a node `n52`, with the theorem `e52 h`. -/
elab "value " h:term:max : tactic => withMainContext do
  let some (_, l, _) := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.eq?
    | throwError "value: the goal is not an equation"
  let rec go (e : Expr) (fuel : Nat) : MetaM Name := do
    let e ← whnfCore e
    if let .const (.str _ n) _ := e then
      if e.constName!.getPrefix.getString! == "N" then return .mkSimple ("e" ++ n.drop 1)
    match fuel, ← unfoldDefinition? e with
    | k + 1, some e' => go e' k
    | _, _ => throwError "value: {e} is not a node"
  let e ← go l.appArg! 100
  evalTactic (← `(tactic| exact $(mkIdent e) $h))

/-! ### The values as linear forms -/

/-- `c + Σ kᵢ aᵢ`, each atom with its syntax. -/
structure Lin where
  ts : List (String × Term × ℤ) := []
  c : ℤ := 0

/-- A node's value: a linear form, or 1 if a comparison holds and else 0. -/
inductive NodeVal | lin (l : Lin) | cond (p : Term)

namespace Lin
def add (x y : Lin) : Lin :=
  { c := x.c + y.c
    ts := (y.ts.foldl (init := x.ts) fun ts (k, a, m) => match ts.find? (·.1 == k) with
      | some _ => ts.map fun t => if t.1 == k then (k, a, t.2.2 + m) else t
      | none => ts ++ [(k, a, m)]).filter (·.2.2 != 0) }
def scale (m : ℤ) (x : Lin) : Lin := if m == 0 then {} else ⟨x.ts.map fun (k, a, n) => (k, a, m * n), m * x.c⟩
def num (z : ℤ) : Term := Syntax.mkNumLit (toString z)
def atom (k : String) (a : Term) : Lin := { ts := [(k, a, 1)] }

def stx (x : Lin) : MetaM Term := do
  let ts ← x.ts.mapM fun (_, a, m) => if m == 1 then pure a else `($(num m) * $a)
  let ts := if x.c == 0 && !ts.isEmpty then ts else ts ++ [num x.c]
  ts.tail.foldlM (fun a b => `($a + $b)) ts.head!

def mul (x y : Lin) : MetaM Lin := do
  if y.ts.isEmpty then return x.scale y.c
  if x.ts.isEmpty then return y.scale x.c
  let mut z := (x.scale y.c).add ({ y with c := 0 }.scale x.c)
  for (k, a, m) in x.ts do
    for (l, b, n) in y.ts do
      z := z.add ((atom s!"{k}*{l}" (← `(($a * $b)))).scale (m * n))
  return z
end Lin

def NodeVal.stx : NodeVal → MetaM Term
  | .lin x => x.stx
  | .cond p => `(if $p then 1 else 0)

/-- The value of operation `f` on the operands' values, simplified as the row's alignment allows. The `node`
tactic then proves it, so a wrong guess here is an error, not a wrong theorem. -/
def nodeOp (f : Fn1 ⊕ Fn2) (vs : List NodeVal) : MetaM NodeVal := do
  let zero := NodeVal.lin {}
  match f, vs with
  | .inl (.cvt ..), [v] => return v
  | .inr (.ibin .add _), [.lin x, .lin y] => return .lin (x.add y)
  | .inr (.ibin .sub _), [.lin x, .lin y] => return .lin (x.add (y.scale (-1)))
  | .inr (.ibin .mulLo _), [.lin x, .lin y] | .inr (.mulWide _), [.lin x, .lin y] => return .lin (← x.mul y)
  | .inr (.shl _), [.lin x, .lin k] => return .lin (x.scale (2 ^ k.c.toNat))
  | .inr (.shr t), [.lin x, .lin k] =>
    if k.c + 2 ≥ t.width.bits then return zero
    let d := Lin.num (2 ^ k.c.toNat)
    let s ← x.stx
    return .lin (.atom s!"({s})/{d}" (← `(($s / $d))))
  | .inr (.ibin .and _), [.lin x, .lin m] =>
    if m.c < 16 then return zero
    let d : ℤ := 2 ^ 64 - m.c
    return .lin { x with c := x.c - x.c % d }
  | .inr (.setp c _), [.lin x, .lin y] =>
    if y.ts.isEmpty && (y.c ≥ 2 ^ 63 || (y.c == 0 && c == .lt)) then return zero
    if x.ts.isEmpty && y.ts.isEmpty then return .lin { c := if c.eval x.c y.c then 1 else 0 }
    let (a, b) := (← x.stx, ← y.stx)
    return .cond (← match c with
      | .ge => `($b ≤ $a) | .gt => `($b < $a) | .le => `($a ≤ $b) | .lt => `($a < $b) | .eq => `($a = $b)
      | _ => `($a ≠ $b))
  | .inr (.pbin .or), [.lin x, v] | .inr (.pbin .or), [v, .lin x] =>
    return if x.c == 0 then v else .lin x
  | .inr (.pbin .or), [.cond p, .cond q] => return .cond (← `($p ∨ $q))
  | .inr (.pbin .and), [.lin x, v] | .inr (.pbin .and), [v, .lin x] => return if x.c == 0 then .lin x else v
  | .inr (.pbin .and), [.cond p, .cond q] => return .cond (← `($p ∧ $q))
  | _, _ => throwError "node_values: no rule for the value of an operation"

unsafe def evalNodeImpl (e : Expr) : MetaM SymTerm := evalExpr SymTerm (mkConst ``SymTerm) e
@[implemented_by evalNodeImpl] opaque evalNode (e : Expr) : MetaM SymTerm

/-- The values of the current namespace's nodes `N.n0`, `N.n1`, …: each node's name and value. A node with a
theorem already, such as `eQ` for `N.nQ`, has the value stated there. -/
def nodeValues (env : Expr) : MetaM (Array (Name × Term)) := do
  let ns ← getCurrNamespace
  let mut known : Std.HashMap Name NodeVal := {}
  let mut out := #[]
  let var (v : Expr) : MetaM Lin := do
    let x ← whnf (← whnf (mkApp env v)).appArg!
    let .fvar x := x | throwError "node_values: no variable for {v}"
    let n := (← x.getUserName).eraseMacroScopes
    return .atom n.toString (mkIdent n)
  let given (n : Name) : MetaM NodeVal := do
    let thm := ns ++ .mkSimple ("e" ++ n.getString!.drop 1)
    if n.getString! == "nT" then
      let cx ← var (mkApp (mkConst ``Var.sreg) (mkConst ``SReg.ctaidX))
      return .lin ((cx.scale 256).add (← var (mkConst ``Var.tid)))
    let some ci := (← getEnv).find? thm | throwError "node_values: no theorem {thm} for the value of {n}"
    forallTelescope ci.type fun _ t => do
      let some (_, _, r) := t.eq? | throwError "node_values: {thm} is not an equation"
      let s ← PrettyPrinter.delab r.appArg!
      let p ← `(($s))
      return .lin (.atom (toString s) (if s.raw.isIdent then s else p))
  let mut i := 0
  while (← getEnv).contains (ns ++ `N ++ .mkSimple s!"n{i}") do
    let n := ns ++ `N ++ .mkSimple s!"n{i}"
    i := i + 1
    let some d := (← getConstInfo n).value? | continue
    let mut vs := []
    for a in d.getAppArgs.toList.drop 1 do
      let v ← if a.isAppOf ``SymTerm.const then do
            let .const z ← evalNode a | throwError "node_values: not a constant"
            pure (.lin { c := z })
          else if a.isAppOf ``SymTerm.var then .lin <$> var a.appArg!
          else match known[a.constName!]? with
            | some v => pure v
            | none => given a.constName!
      vs := vs ++ [v]
    let f ← match ← evalNode d with
      | .app1 f _ => pure (.inl f) | .app2 f _ _ => pure (.inr f)
      | _ => throwError "node_values: {n} is not an operation on one or two operands"
    let v ← nodeOp f vs
    known := known.insert n v
    out := out.push (n, ← v.stx)
  return out

/-- The offset of the first parameter that `t` reads. -/
def firstParam : SymTerm → Option ℕ
  | .var (.param off _) => some off
  | .app1 _ x => firstParam x
  | .app2 _ x y => firstParam x <|> firstParam y
  | .app3 _ x y z => firstParam x <|> firstParam y <|> firstParam z
  | _ => none

/-- `node_values (h : Facts cx tid q r …) in env` finds the value `v` of each integer term `N.n5` that `record_paths`
named and proves `theorem e5 (h : Facts …) : N.n5.eval env = some v`, after `eT`, `eR` and `eQ` for the thread `N.nT`,
its window `N.nR` and its row `N.nQ`. `Facts` is the file's own conjunction, which starts with `ThreadOk` and goes on
with `RowOk` and other bounds, and which the arithmetic reads. -/
elab "node_values " "(" h:ident " : " facts:term ")" " in " env:term : command => do
  let id (s : String) := mkIdent (.mkSimple s)
  let row := (← getCurrNamespace) ++ `N.nR
  let some off := firstParam (← Command.liftTermElabM (evalNode (mkConst row))) | throwError "node_values: {row} reads no parameter"
  let off := quote off
  let add (e : String) (n : Name) (v : Term) (pf : Term) : Command.CommandElabM Unit := do
    unless (← getEnv).contains ((← getCurrNamespace) ++ .mkSimple e) do
      Command.elabCommand (← `(command| theorem $(id e) ($h : $facts) : SymTerm.eval $env $(mkIdent n) = some $v := $pf))
  let all ← `(($(h).1.eval $off rfl rfl rfl))
  add "eT" `N.nT (← `(256 * $(id "cx") + $(id "tid"))) (← `($all.1))
  add "eR" `N.nR (id "r") (← `($all.2.1))
  add "eQ" `N.nQ (id "q") (← `($all.2.2))
  let vs ← Command.runTermElabM fun _ => do
    nodeValues (← Term.elabTermEnsuringType env (← mkArrow (mkConst ``Var) (← mkAppM ``Option #[mkConst ``Int])))
  for (n, v) in vs do
    let e := mkIdent (.mkSimple ("e" ++ n.getString!.drop 1))
    Command.elabCommand (← `(command| theorem $e ($h : $facts) : SymTerm.eval $env $(mkIdent n) = some $v := by
      have bounds := $h
      simp only [$(mkIdent `Facts):ident, ThreadOk, RowOk, StepOk] at bounds
      node $h []))
end

end Sol.IntEval
