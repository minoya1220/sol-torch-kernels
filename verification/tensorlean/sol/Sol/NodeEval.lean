import Sol.IntEval
import Mathlib.Tactic.IntervalCases

/-!
# One tactic for the value of a kernel's integer term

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

/-- Masking a multiple of 16 with a number below 16 gives 0. -/
theorem ev_low {x c : ℤ} (hc : 0 ≤ c ∧ c < 16) (hx : Full .w64 x) (h : x % 16 = 0) :
    Fn2.eval (.ibin .and ⟨.b, .w64⟩) x c = some 0 := by
  rw [ev_and_b hx ⟨hc.1, by simp only [Width.bits]; omega⟩]
  have h0 : x.toNat % 2 ^ 4 = 0 := by omega
  have h1 : (x.toNat &&& c.toNat) % 2 ^ 4 = 0 := by rw [Nat.and_mod_two_pow, h0, Nat.zero_and]
  have h2 : x.toNat &&& c.toNat ≤ c.toNat := Nat.and_le_right
  congr 1; omega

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

/-- A row's first byte, `base + e * (q * stride)`, from the row `q`: a 32-bit product, scaled to 64 bits. -/
theorem rowPtr_eval {nQ nP : SymTerm} {q stride base e : ℤ} {sOff pOff : Nat}
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param pOff .w64)) (.app2 (.mulWide ⟨.s, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) nQ (.var (.param sOff .w32))) (.const e)))
    (hQ : nQ.eval env = some q) (hs : env (.param sOff .w32) = some stride) (hb : env (.param pOff .w64) = some base)
    (q0 : 0 ≤ q) (s0 : 0 ≤ stride) (s1 : stride < 2 ^ 31) (hq : q * stride < 2 ^ 31) (b0 : 0 ≤ base)
    (hend : base + e * (q * stride) < 2 ^ 62) (he : 0 ≤ e ∧ e < 2 ^ 31 := by norm_num)
    (hq1 : q < 2 ^ 31) :
    nP.eval env = some (base + e * (q * stride)) := by
  have qs := mul_nonneg q0 s0
  have eqs := mul_nonneg he.1 qs
  subst hP
  have m := (eval_app2 (f := .ibin .mulLo ⟨.s, .w32⟩) hQ ((eval_var _).trans hs)).trans
    (ev_mulLo ⟨q0, by simp only [Width.bits]; omega⟩ ⟨s0, by simp only [Width.bits]; omega⟩ ⟨qs, by simp only [Width.bits]; omega⟩)
  have w := (eval_app2 (f := .mulWide ⟨.s, .w32⟩) m (eval_const e)).trans
    (ev_mulWide32 rfl ⟨qs, by simp only [Width.bits]; omega⟩ ⟨he.1, by simp only [Width.bits]; omega⟩
      ⟨by rw [mul_comm]; exact eqs, by rw [mul_comm]; simp only [Width.bits]; omega⟩)
  refine ((eval_app2 (f := .ibin .add ⟨.s, .w64⟩) ((eval_var _).trans hb) w).trans (ev_add ?_ ?_ ?_)).trans (congrArg some (by ring))
  · exact ⟨b0, by simp only [Width.bits]; omega⟩
  · exact ⟨by rw [mul_comm]; exact eqs, by rw [mul_comm]; simp only [Width.bits]; omega⟩
  · exact ⟨by rw [mul_comm _ e]; omega, by rw [mul_comm _ e]; simp only [Width.bits]; omega⟩
end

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
    if hd.isConstOf ``SymTerm.var then return ← `(eval_var _)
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
    if lit < 16 then evalTactic (← `(tactic| exact ev_low (by norm_num) (by node_bnd) (by omega)))
    else
      let k := Syntax.mkNumLit (toString (2 ^ 64 - lit.toNat).log2)
      evalTactic (← `(tactic| exact (ev_round $k (by norm_num) (by norm_num) (by node_bnd)).trans (congrArg some (by norm_num; omega))))
  else
    let rule ← if op == ``Fn2.shl then
        `(ev_shl' (by norm_num) (by simp only [Width.bits]; norm_num) (by (try simp only [Int.reduceToNat, Int.reducePow]) <;> node_bnd))
      else if op == ``Fn2.shr then `(ev_shr' (by norm_num) (by simp only [Width.bits]; norm_num) (by node_bnd))
      else if op == ``Fn2.mulWide then `(ev_mulWide32 rfl (by node_bnd) (by node_bnd) (by node_bnd))
      else if op == ``Fn1.cvt then `(ev_cvt_s32_s64 (by node_bnd))
      else if ib == ``IBin.add then `(ev_add (by node_bnd) (by node_bnd) (by node_bnd))
      else if ib == ``IBin.sub then `(ev_sub (by node_bnd) (by node_bnd) (by node_bnd))
      else if ib == ``IBin.mulLo then `(ev_mulLo (by node_bnd) (by node_bnd) (by node_bnd))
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
      if n.startsWith "n" && (n.drop 1).all Char.isDigit then return .mkSimple ("e" ++ n.drop 1)
    match fuel, ← unfoldDefinition? e with
    | k + 1, some e' => go e' k
    | _, _ => throwError "value: {e} is not a node"
  let e ← go l.appArg! 100
  evalTactic (← `(tactic| exact $(mkIdent e) $h))

/-- `node_values {s : Sh} (h : Pre s) in envI s using facts h`, followed by lines `| n52 = v`, states and
proves for each line `theorem e52 {s : Sh} (h : Pre s) : n52.eval (envI s) = some v`. `facts h` gives the
bounds that the arithmetic needs. Operands come before the nodes that use them. -/
syntax nodeValue := "| " ident " = " term
syntax "node_values " bracketedBinder* " in " term " using " term ppLine nodeValue* : command
macro_rules
  | `(node_values $bs* in $env using $facts $vs:nodeValue*) => do
    let some h := bs.back?.bind fun b => (b.raw.find? (·.isIdent)) | Macro.throwError "node_values: no hypothesis"
    let h : Ident := ⟨h⟩
    let cmds ← vs.mapM fun v => do
      let `(nodeValue| | $n:ident = $t:term) := v | Macro.throwUnsupported
      let e := mkIdentFrom n (.mkSimple ("e" ++ n.getId.toString.drop 1))
      `(command| theorem $e $bs* : SymTerm.eval $env $n = some $t := by
          have := $facts
          node $h [])
    return mkNullNode cmds
end

end Sol.IntEval
