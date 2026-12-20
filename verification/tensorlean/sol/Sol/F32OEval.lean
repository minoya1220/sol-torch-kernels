import Sol.F32ONodes
import Sol.F32Eval

/-! # Address facts for the fp32 two-input kernel with two outer dimensions

Row `q` of a tensor with outer strides `s0`, `s1` starts at `ptr + 4 ((q mod S0) s0 + (q / S0) s1)`,
where `S0` is the first outer size. Every term of this kernel except the three row starts is a term of
the one-outer-dimension kernel (`F32Eval.lean`) built the same way from the same subterms. So for a
per-thread shape `s` whose input pointers are the row starts (`s.a = a0 + 4 (...)`, `s.sa = 0`, as
`OkO` states) and whose output stride is the first outer stride `so0` (with `so1 = S0 so0`, a dense
output), each term evaluates under `envIO` as the matching `F32` term does under `envI s` (`t`, by
congruence from its operands), and every `F32` lemma carries over. The row starts are proved here. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32O
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW envI)

/-- The launch constants that a shape `Sh` does not hold. -/
structure Ext where
  a0 : ℤ
  b0 : ℤ
  S0 : ℤ
  sa0 : ℤ
  sa1 : ℤ
  sb0 : ℤ
  sb1 : ℤ
  so1 : ℤ

/-- The kernel's integer valuation: launch values from the shape (the output's first outer stride is
`s.so`), the input pointers, first outer size and remaining outer strides from `x`. -/
def envIO (s : Sh) (x : Ext) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some x.a0
  | .param 8 .w64 => some x.b0
  | .param 16 .w64 => some s.o
  | .param 24 .w32 => some s.n
  | .param 28 .w32 => some s.W
  | .param 32 .w32 => some s.T
  | .param 36 .w32 => some x.S0
  | .param 44 .w32 => some x.sa0
  | .param 48 .w32 => some x.sa1
  | .param 52 .w32 => some x.sb0
  | .param 56 .w32 => some x.sb1
  | .param 60 .w32 => some s.so
  | .param 64 .w32 => some x.so1
  | _ => none

/-- Row `q`'s offset in elements for outer strides `s0`, `s1`. -/
def off (S0 s0 s1 q : ℤ) : ℤ := (q % S0) * s0 + (q / S0) * s1

/-- How the shape relates to the launch constants: its input pointers are the thread's row starts, its
input strides are 0, and the outer sizes and strides fit. -/
structure OkO (s : Sh) (x : Ext) : Prop where
  S01 : 1 ≤ x.S0
  S02 : x.S0 < 2 ^ 31
  sa00 : 0 ≤ x.sa0
  sa01 : x.sa0 < 2 ^ 31
  sa10 : 0 ≤ x.sa1
  sa11 : x.sa1 < 2 ^ 31
  sb00 : 0 ≤ x.sb0
  sb01 : x.sb0 < 2 ^ 31
  sb10 : 0 ≤ x.sb1
  sb11 : x.sb1 < 2 ^ 31
  so10 : 0 ≤ x.so1
  so11 : x.so1 < 2 ^ 31
  so1e : x.so1 = x.S0 * s.so
  qa : off x.S0 x.sa0 x.sa1 s.q < 2 ^ 31
  qb : off x.S0 x.sb0 x.sb1 s.q < 2 ^ 31
  a00 : 0 ≤ x.a0
  b00 : 0 ≤ x.b0
  ha : s.a = x.a0 + 4 * off x.S0 x.sa0 x.sa1 s.q
  hb : s.b = x.b0 + 4 * off x.S0 x.sb0 x.sb1 s.q
  hsa : s.sa = 0
  hsb : s.sb = 0

/-- What a thread with work needs. -/
structure PreWO (s : Sh) (x : Ext) : Prop extends PreW s where
  k : OkO s x

theorem cg1 {f : Fn1} {a a' : SymTerm} {env env' : Var → Option ℤ} (hf : ∀ w, f ≠ .initCell w)
    (ha : a.eval env = a'.eval env') :
    (SymTerm.app1 f a).eval env = (SymTerm.app1 f a').eval env' := by
  cases f
  case initCell w => exact absurd rfl (hf w)
  all_goals simp [SymTerm.eval, ha]
theorem cg2 {f : Fn2} {a b a' b' : SymTerm} {env env' : Var → Option ℤ} (ha : a.eval env = a'.eval env')
    (hb : b.eval env = b'.eval env') : (SymTerm.app2 f a b).eval env = (SymTerm.app2 f a' b').eval env' := by
  show (do f.eval (← a.eval env) (← b.eval env)) = (do f.eval (← a'.eval env') (← b'.eval env'))
  rw [ha, hb]
theorem cg3 {a b c a' b' c' : SymTerm} {env env' : Var → Option ℤ} (ha : a.eval env = a'.eval env')
    (hb : b.eval env = b'.eval env') (hc : c.eval env = c'.eval env') :
    (SymTerm.app3 .selp a b c).eval env = (SymTerm.app3 .selp a' b' c').eval env' := by
  show (do if (← a.eval env) = 1 then b.eval env else c.eval env) =
    (do if (← a'.eval env') = 1 then b'.eval env' else c'.eval env')
  rw [ha, hb, hc]

theorem eval_app3 {env : Var → Option ℤ} {t : ITy} {a b c : SymTerm} {x y z : ℤ}
    (ha : a.eval env = some x) (hb : b.eval env = some y) (hc : c.eval env = some z) :
    (SymTerm.app3 (.madLo t) a b c).eval env = Fn3.eval (.madLo t) x y z := by
  show (do Fn3.eval (.madLo t) (← a.eval env) (← b.eval env) (← c.eval env)) = _
  rw [ha, hb, hc]; rfl

theorem ev_madLo32 {x y z : ℤ} (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 31) :
    Fn3.eval (.madLo ⟨.s, .w32⟩) x y z = some (x * y + z) := by
  simp only [Fn3.eval, Width.bits]
  rw [Int.emod_eq_of_lt h0 (by omega)]


theorem t0 (s : Sh) (x : Ext) : N.n0.eval (envIO s x) = F32.N.n0.eval (envI s) := rfl
theorem t1 (s : Sh) (x : Ext) : N.n1.eval (envIO s x) = F32.N.n1.eval (envI s) := rfl
theorem t2 (s : Sh) (x : Ext) : N.n2.eval (envIO s x) = F32.N.n2.eval (envI s) :=
  cg2 (t0 s x) (t1 s x)
theorem t3 (s : Sh) (x : Ext) : N.n3.eval (envIO s x) = F32.N.n3.eval (envI s) := rfl
theorem t4 (s : Sh) (x : Ext) : N.n4.eval (envIO s x) = F32.N.n4.eval (envI s) :=
  cg2 (t2 s x) (t3 s x)
theorem t5 (s : Sh) (x : Ext) : N.n5.eval (envIO s x) = F32.N.n5.eval (envI s) := rfl
theorem t6 (s : Sh) (x : Ext) : N.n6.eval (envIO s x) = F32.N.n6.eval (envI s) :=
  cg2 (t4 s x) (t5 s x)
theorem t7 (s : Sh) (x : Ext) : N.n7.eval (envIO s x) = F32.N.n7.eval (envI s) := rfl
theorem t8 (s : Sh) (x : Ext) : N.n8.eval (envIO s x) = F32.N.n8.eval (envI s) := rfl
theorem t9 (s : Sh) (x : Ext) : N.n9.eval (envIO s x) = F32.N.n9.eval (envI s) :=
  cg2 (t7 s x) (t8 s x)
theorem t10 (s : Sh) (x : Ext) : N.n10.eval (envIO s x) = F32.N.n10.eval (envI s) := rfl
theorem t11 (s : Sh) (x : Ext) : N.n11.eval (envIO s x) = F32.N.n11.eval (envI s) :=
  cg2 (t9 s x) (t10 s x)
theorem t12 (s : Sh) (x : Ext) : N.n12.eval (envIO s x) = F32.N.n12.eval (envI s) :=
  cg2 (t4 s x) (t11 s x)
theorem t13 (s : Sh) (x : Ext) : N.n13.eval (envIO s x) = F32.N.n13.eval (envI s) :=
  cg2 (t12 s x) (t11 s x)
theorem t14 (s : Sh) (x : Ext) : N.n14.eval (envIO s x) = F32.N.n14.eval (envI s) :=
  cg2 (t4 s x) (t13 s x)
theorem t15 (s : Sh) (x : Ext) : N.n15.eval (envIO s x) = F32.N.n15.eval (envI s) := rfl
theorem t16 (s : Sh) (x : Ext) : N.n16.eval (envIO s x) = F32.N.n16.eval (envI s) :=
  cg2 (t14 s x) (t15 s x)
theorem t17 (s : Sh) (x : Ext) : N.n17.eval (envIO s x) = F32.N.n17.eval (envI s) :=
  cg1 (fun _ h => by cases h) (t16 s x)
theorem t18 (s : Sh) (x : Ext) : N.n18.eval (envIO s x) = F32.N.n18.eval (envI s) := rfl
theorem t19 (s : Sh) (x : Ext) : N.n19.eval (envIO s x) = F32.N.n19.eval (envI s) :=
  cg2 (t11 s x) (t4 s x)
theorem t20 (s : Sh) (x : Ext) : N.n20.eval (envIO s x) = F32.N.n20.eval (envI s) := rfl
theorem t21 (s : Sh) (x : Ext) : N.n21.eval (envIO s x) = F32.N.n21.eval (envI s) :=
  cg2 (t19 s x) (t20 s x)
theorem t22 (s : Sh) (x : Ext) : N.n22.eval (envIO s x) = F32.N.n22.eval (envI s) :=
  cg2 (t4 s x) (t13 s x)
theorem t23 (s : Sh) (x : Ext) : N.n23.eval (envIO s x) = F32.N.n23.eval (envI s) :=
  cg2 (t21 s x) (t22 s x)
theorem t24 (s : Sh) (x : Ext) : N.n24.eval (envIO s x) = F32.N.n24.eval (envI s) := rfl
theorem t25 (s : Sh) (x : Ext) : N.n25.eval (envIO s x) = F32.N.n25.eval (envI s) :=
  cg3 (t23 s x) (t24 s x) (t20 s x)
theorem t26 (s : Sh) (x : Ext) : N.n26.eval (envIO s x) = F32.N.n26.eval (envI s) :=
  cg2 (t12 s x) (t25 s x)
theorem t37 (s : Sh) (x : Ext) : N.n37.eval (envIO s x) = F32.N.n29.eval (envI s) := rfl
theorem t41 (s : Sh) (x : Ext) : N.n41.eval (envIO s x) = F32.N.n33.eval (envI s) := rfl
theorem t44 (s : Sh) (x : Ext) : N.n44.eval (envIO s x) = F32.N.n36.eval (envI s) := rfl
theorem t50 (s : Sh) (x : Ext) : N.n50.eval (envIO s x) = F32.N.n42.eval (envI s) := rfl
theorem t51 (s : Sh) (x : Ext) : N.n51.eval (envIO s x) = F32.N.n43.eval (envI s) :=
  cg1 (fun _ h => by cases h) (t50 s x)
theorem t63 (s : Sh) (x : Ext) : N.n63.eval (envIO s x) = F32.N.n53.eval (envI s) := rfl
theorem t78 (s : Sh) (x : Ext) : N.n78.eval (envIO s x) = F32.N.n66.eval (envI s) := rfl
theorem t87 (s : Sh) (x : Ext) : N.n87.eval (envIO s x) = F32.N.n75.eval (envI s) := rfl
theorem t92 (s : Sh) (x : Ext) : N.n92.eval (envIO s x) = F32.N.n80.eval (envI s) := rfl
theorem t97 (s : Sh) (x : Ext) : N.n97.eval (envIO s x) = F32.N.n85.eval (envI s) := rfl
theorem t99 (s : Sh) (x : Ext) : N.n99.eval (envIO s x) = F32.N.n87.eval (envI s) := rfl

theorem e29 {s : Sh} {x : Ext} (hk : OkO s x) : n29.eval (envIO s x) = some x.S0 := by
  have := hk.S01; have := hk.S02
  have hW : Full .w32 x.S0 := by bnd
  have hK : Full .w32 (2 ^ 31 - 1) := by bnd
  have h28 : n28.eval (envIO s x) = some x.S0 := by
    rw [show n28 = .app2 (.ibin .and ⟨.b, .w32⟩) (.var (.param 36 .w32)) (.const (2 ^ 31 - 1)) from rfl,
      eval_app2 (eval_var _) (eval_const _), ev_and_b hW hK]
    have hand : (x.S0.toNat &&& (2 ^ 31 - 1 : ℤ).toNat) = x.S0.toNat := by
      rw [show ((2 ^ 31 - 1 : ℤ).toNat) = 2 ^ 31 - 1 from rfl, nat_and_mask_low (by omega)]
    rw [hand, Int.toNat_of_nonneg (by omega)]
  rw [show n29 = .app2 (.ibin .max ⟨.s, .w32⟩) n28 (.const 1) from rfl, eval_app2 h28 (eval_const _)]
  simp only [Fn2.eval, IBin.eval, Option.map_some]
  rw [read_half (by bnd), read_half (by bnd), max_eq_left (by omega), emod_full (by bnd)]

theorem e26' {s : Sh} {x : Ext} (h : PreT s) : n26.eval (envIO s x) = some s.q := (t26 s x).trans (F32.e26 h)

theorem qFacts {s : Sh} {x : Ext} (h : PreT s) (hk : OkO s x) :
    0 ≤ s.q ∧ s.q < 2 ^ 31 ∧ 0 ≤ s.q / x.S0 ∧ s.q / x.S0 * x.S0 ≤ s.q ∧ 0 ≤ s.q % x.S0 ∧
      s.q % x.S0 < x.S0 ∧ s.q % x.S0 + x.S0 * (s.q / x.S0) = s.q ∧ s.q / x.S0 ≤ s.q := by
  have hq := qW h; have := h.t1; have := hk.S01
  have e := Int.emod_add_ediv_mul s.q x.S0
  refine ⟨hq.1, by omega, Int.ediv_nonneg hq.1 (by omega), Int.ediv_mul_le _ (by omega),
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), by linarith,
    Int.ediv_le_self _ hq.1⟩

theorem e30 {s : Sh} {x : Ext} (h : PreT s) (hk : OkO s x) : n30.eval (envIO s x) = some (s.q / x.S0) := by
  have := qFacts h hk; have := hk.S01; have := hk.S02
  rw [show n30 = .app2 (.ibin .div ⟨.s, .w32⟩) n26 n29 from rfl, eval_app2 (e26' h) (e29 hk),
    ev_div (by bnd) (by bnd) (by omega)]

theorem e32 {s : Sh} {x : Ext} (h : PreT s) (hk : OkO s x) : n32.eval (envIO s x) = some (s.q % x.S0) := by
  have hf := qFacts h hk; have := hk.S01; have := hk.S02
  have hc : s.q / x.S0 * x.S0 = x.S0 * (s.q / x.S0) := mul_comm _ _
  have := Int.mul_nonneg hf.2.2.1 (by omega : (0 : ℤ) ≤ x.S0)
  have h31 : n31.eval (envIO s x) = some (s.q / x.S0 * x.S0) := by
    rw [show n31 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) n30 n29 from rfl, eval_app2 (e30 h hk) (e29 hk),
      ev_mulLo (by bnd) (by bnd) (by bnd)]
  rw [show n32 = .app2 (.ibin .sub ⟨.s, .w32⟩) n26 n31 from rfl, eval_app2 (e26' h) h31,
    ev_sub (by bnd) (by bnd) (by bnd)]
  congr 1; linarith

/-- A row start: `ptr + 4 ((q mod S0) s0 + (q / S0) s1)` (64-bit). -/
theorem rowStart {s : Sh} {x : Ext} (h : PreT s) (hk : OkO s x) {nS0 nS1 nM nD nW nP : SymTerm}
    {ptr s0 s1 : ℤ} {o0 o1 pOff : Nat}
    (hS0 : nS0 = .var (.param o0 .w32)) (hS0v : envIO s x (.param o0 .w32) = some s0)
    (hS1 : nS1 = .var (.param o1 .w32)) (hS1v : envIO s x (.param o1 .w32) = some s1)
    (hM : nM = .app2 (.ibin .mulLo ⟨.s, .w32⟩) n30 nS1)
    (hD : nD = .app3 (.madLo ⟨.s, .w32⟩) n32 nS0 nM)
    (hW : nW = .app2 (.mulWide ⟨.s, .w32⟩) nD (.const 4))
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param pOff .w64)) nW)
    (hPv : envIO s x (.param pOff .w64) = some ptr)
    (h00 : 0 ≤ s0) (h01 : s0 < 2 ^ 31) (h10 : 0 ≤ s1) (h11 : s1 < 2 ^ 31)
    (hoff : off x.S0 s0 s1 s.q < 2 ^ 31) (hp0 : 0 ≤ ptr) (hend : ptr + 4 * off x.S0 s0 s1 s.q < 2 ^ 62) :
    nP.eval (envIO s x) = some (ptr + 4 * off x.S0 s0 s1 s.q) := by
  have hf := qFacts h hk; have := hk.S01
  have m0 := Int.mul_nonneg hf.2.2.2.2.1 h00
  have m1 := Int.mul_nonneg hf.2.2.1 h10
  unfold off at hoff hend ⊢
  have hMe : nM.eval (envIO s x) = some (s.q / x.S0 * s1) := by
    rw [hM, eval_app2 (e30 h hk) (by rw [hS1]; exact hS1v), ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hDe : nD.eval (envIO s x) = some (s.q % x.S0 * s0 + s.q / x.S0 * s1) := by
    rw [hD, eval_app3 (e32 h hk) (by rw [hS0]; exact hS0v) hMe, ev_madLo32 (by omega) (by omega)]
  have hWe : nW.eval (envIO s x) = some ((s.q % x.S0 * s0 + s.q / x.S0 * s1) * 4) := by
    rw [hW, eval_app2 hDe (eval_const _), ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  rw [hP, eval_app2 (by rw [eval_var]; exact hPv) hWe, ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring

theorem e39 {s : Sh} {x : Ext} (h : PreWO s x) : n39.eval (envIO s x) = some s.P := by
  have hk := h.k; have hT := h.toPreT; have hf := qFacts hT hk
  have hoff : off x.S0 s.so x.so1 s.q = s.q * s.so := by
    unfold off; rw [hk.so1e]
    have e := hf.2.2.2.2.2.2.1
    calc s.q % x.S0 * s.so + s.q / x.S0 * (x.S0 * s.so) = (s.q % x.S0 + x.S0 * (s.q / x.S0)) * s.so := by ring
      _ = s.q * s.so := by rw [e]
  have hqo := h.qo; have := h.oEnd; have := h.o0; have := Int.mul_nonneg hf.1 h.so0; have := hT.W1
  have r := rowStart (nS0 := n33) (nS1 := n34) (nM := n35) (nD := n36) (nW := n38) (nP := n39)
    (o0 := 60) (o1 := 64) (pOff := 16) hT hk rfl rfl rfl rfl rfl rfl rfl rfl rfl h.so0 h.so1 hk.so10 hk.so11
    (by rw [hoff]; exact hqo) h.o0 (by rw [hoff]; omega)
  rw [r, hoff]; rfl

theorem e60 {s : Sh} {x : Ext} (h : PreWO s x) : n60.eval (envIO s x) = some s.a := by
  have hk := h.k; have hT := h.toPreT; have := hT.W1
  have := h.aEnd; have := hk.a00; have hf := qFacts hT hk
  have m0 := Int.mul_nonneg hf.2.2.2.2.1 hk.sa00; have m1 := Int.mul_nonneg hf.2.2.1 hk.sa10
  have ho : 0 ≤ off x.S0 x.sa0 x.sa1 s.q := by unfold off; omega
  rw [hk.ha]
  exact rowStart (nS0 := n55) (nS1 := n56) (nM := n57) (nD := n58) (nW := n59) (nP := n60)
    (o0 := 44) (o1 := 48) (pOff := 0) hT hk rfl rfl rfl rfl rfl rfl rfl rfl rfl hk.sa00 hk.sa01 hk.sa10 hk.sa11
    hk.qa hk.a00 (by
      have e := h.aEnd; rw [hk.ha, hk.hsa, mul_zero, mul_zero, add_zero] at e
      have := hT.W1; omega)

theorem e72 {s : Sh} {x : Ext} (h : PreWO s x) : n72.eval (envIO s x) = some s.b := by
  have hk := h.k; have hT := h.toPreT; have := hT.W1
  have := h.bEnd; have := hk.b00; have hf := qFacts hT hk
  have m0 := Int.mul_nonneg hf.2.2.2.2.1 hk.sb00; have m1 := Int.mul_nonneg hf.2.2.1 hk.sb10
  have ho : 0 ≤ off x.S0 x.sb0 x.sb1 s.q := by unfold off; omega
  rw [hk.hb]
  exact rowStart (nS0 := n67) (nS1 := n68) (nM := n69) (nD := n70) (nW := n71) (nP := n72)
    (o0 := 52) (o1 := 56) (pOff := 8) hT hk rfl rfl rfl rfl rfl rfl rfl rfl rfl hk.sb00 hk.sb01 hk.sb10 hk.sb11
    hk.qb hk.b00 (by
      have e := h.bEnd; rw [hk.hb, hk.hsb, mul_zero, mul_zero, add_zero] at e
      have := hT.W1; omega)

theorem t39 {s : Sh} {x : Ext} (h : PreWO s x) : N.n39.eval (envIO s x) = F32.N.n31.eval (envI s) := by
  rw [e39 h, F32.e31 h.toPreW]

theorem t60 {s : Sh} {x : Ext} (h : PreWO s x) : N.n60.eval (envIO s x) = F32.N.n50.eval (envI s) := by
  rw [e60 h, F32.e50 h.toPreW]; simp [Sh.A, h.k.hsa]

theorem t72 {s : Sh} {x : Ext} (h : PreWO s x) : N.n72.eval (envIO s x) = F32.N.n60.eval (envI s) := by
  rw [e72 h, F32.e60 h.toPreW]; simp [Sh.B, h.k.hsb]


theorem t40 {s : Sh} {x : Ext} (h : PreWO s x) : N.n40.eval (envIO s x) = F32.N.n32.eval (envI s) :=
  cg2 (t39 h) (t15 s x)
theorem t42 {s : Sh} {x : Ext} (h : PreWO s x) : N.n42.eval (envIO s x) = F32.N.n34.eval (envI s) :=
  cg2 (t40 h) (t41 s x)
theorem t43 {s : Sh} {x : Ext} (h : PreWO s x) : N.n43.eval (envIO s x) = F32.N.n35.eval (envI s) :=
  cg2 (t40 h) (t42 h)
theorem t45 {s : Sh} {x : Ext} (h : PreWO s x) : N.n45.eval (envIO s x) = F32.N.n37.eval (envI s) :=
  cg2 (t43 h) (t44 s x)
theorem t46 {s : Sh} {x : Ext} (h : PreWO s x) : N.n46.eval (envIO s x) = F32.N.n38.eval (envI s) :=
  cg2 (t45 h) (t40 h)
theorem t47 {s : Sh} {x : Ext} (h : PreWO s x) : N.n47.eval (envIO s x) = F32.N.n39.eval (envI s) :=
  cg2 (t17 s x) (t46 h)
theorem t48 {s : Sh} {x : Ext} (h : PreWO s x) : N.n48.eval (envIO s x) = F32.N.n40.eval (envI s) :=
  cg2 (t47 h) (t20 s x)
theorem t49 {s : Sh} {x : Ext} (h : PreWO s x) : N.n49.eval (envIO s x) = F32.N.n41.eval (envI s) :=
  cg2 (t47 h) (t37 s x)
theorem t52 {s : Sh} {x : Ext} (h : PreWO s x) : N.n52.eval (envIO s x) = F32.N.n44.eval (envI s) :=
  cg2 (t49 h) (t51 s x)
theorem t53 {s : Sh} {x : Ext} (h : PreWO s x) : N.n53.eval (envIO s x) = F32.N.n45.eval (envI s) :=
  cg2 (t48 h) (t52 h)
theorem t61 {s : Sh} {x : Ext} (h : PreWO s x) : N.n61.eval (envIO s x) = F32.N.n51.eval (envI s) :=
  cg2 (t47 h) (t15 s x)
theorem t62 {s : Sh} {x : Ext} (h : PreWO s x) : N.n62.eval (envIO s x) = F32.N.n52.eval (envI s) :=
  cg2 (t60 h) (t61 h)
theorem t64 {s : Sh} {x : Ext} (h : PreWO s x) : N.n64.eval (envIO s x) = F32.N.n54.eval (envI s) :=
  cg2 (t62 h) (t63 s x)
theorem t65 {s : Sh} {x : Ext} (h : PreWO s x) : N.n65.eval (envIO s x) = F32.N.n55.eval (envI s) :=
  cg2 (t64 h) (t20 s x)
theorem t73 {s : Sh} {x : Ext} (h : PreWO s x) : N.n73.eval (envIO s x) = F32.N.n61.eval (envI s) :=
  cg2 (t72 h) (t61 h)
theorem t74 {s : Sh} {x : Ext} (h : PreWO s x) : N.n74.eval (envIO s x) = F32.N.n62.eval (envI s) :=
  cg2 (t73 h) (t63 s x)
theorem t75 {s : Sh} {x : Ext} (h : PreWO s x) : N.n75.eval (envIO s x) = F32.N.n63.eval (envI s) :=
  cg2 (t74 h) (t20 s x)
theorem t76 {s : Sh} {x : Ext} (h : PreWO s x) : N.n76.eval (envIO s x) = F32.N.n64.eval (envI s) :=
  cg2 (t39 h) (t61 h)
theorem t77 {s : Sh} {x : Ext} (h : PreWO s x) : N.n77.eval (envIO s x) = F32.N.n65.eval (envI s) :=
  cg2 (t76 h) (t63 s x)
theorem t79 {s : Sh} {x : Ext} (h : PreWO s x) : N.n79.eval (envIO s x) = F32.N.n67.eval (envI s) :=
  cg2 (t77 h) (t78 s x)
theorem t80 {s : Sh} {x : Ext} (h : PreWO s x) : N.n80.eval (envIO s x) = F32.N.n68.eval (envI s) :=
  cg2 (t79 h) (t37 s x)
theorem t81 {s : Sh} {x : Ext} (h : PreWO s x) : N.n81.eval (envIO s x) = F32.N.n69.eval (envI s) :=
  cg2 (t79 h) (t1 s x)
theorem t82 {s : Sh} {x : Ext} (h : PreWO s x) : N.n82.eval (envIO s x) = F32.N.n70.eval (envI s) :=
  cg2 (t79 h) (t63 s x)
theorem t83 {s : Sh} {x : Ext} (h : PreWO s x) : N.n83.eval (envIO s x) = F32.N.n71.eval (envI s) :=
  cg2 (t62 h) (t1 s x)
theorem t84 {s : Sh} {x : Ext} (h : PreWO s x) : N.n84.eval (envIO s x) = F32.N.n72.eval (envI s) :=
  cg2 (t73 h) (t1 s x)
theorem t85 {s : Sh} {x : Ext} (h : PreWO s x) : N.n85.eval (envIO s x) = F32.N.n73.eval (envI s) :=
  cg2 (t47 h) (t51 s x)
theorem t86 {s : Sh} {x : Ext} (h : PreWO s x) : N.n86.eval (envIO s x) = F32.N.n74.eval (envI s) :=
  cg2 (t48 h) (t85 h)
theorem t88 {s : Sh} {x : Ext} (h : PreWO s x) : N.n88.eval (envIO s x) = F32.N.n76.eval (envI s) :=
  cg2 (t47 h) (t87 s x)
theorem t89 {s : Sh} {x : Ext} (h : PreWO s x) : N.n89.eval (envIO s x) = F32.N.n77.eval (envI s) :=
  cg2 (t47 h) (t10 s x)
theorem t90 {s : Sh} {x : Ext} (h : PreWO s x) : N.n90.eval (envIO s x) = F32.N.n78.eval (envI s) :=
  cg2 (t89 h) (t51 s x)
theorem t91 {s : Sh} {x : Ext} (h : PreWO s x) : N.n91.eval (envIO s x) = F32.N.n79.eval (envI s) :=
  cg2 (t88 h) (t90 h)
theorem t93 {s : Sh} {x : Ext} (h : PreWO s x) : N.n93.eval (envIO s x) = F32.N.n81.eval (envI s) :=
  cg2 (t47 h) (t92 s x)
theorem t94 {s : Sh} {x : Ext} (h : PreWO s x) : N.n94.eval (envIO s x) = F32.N.n82.eval (envI s) :=
  cg2 (t47 h) (t15 s x)
theorem t95 {s : Sh} {x : Ext} (h : PreWO s x) : N.n95.eval (envIO s x) = F32.N.n83.eval (envI s) :=
  cg2 (t94 h) (t51 s x)
theorem t96 {s : Sh} {x : Ext} (h : PreWO s x) : N.n96.eval (envIO s x) = F32.N.n84.eval (envI s) :=
  cg2 (t93 h) (t95 h)
theorem t98 {s : Sh} {x : Ext} (h : PreWO s x) : N.n98.eval (envIO s x) = F32.N.n86.eval (envI s) :=
  cg2 (t47 h) (t97 s x)
theorem t100 {s : Sh} {x : Ext} (h : PreWO s x) : N.n100.eval (envIO s x) = F32.N.n88.eval (envI s) :=
  cg2 (t47 h) (t99 s x)
theorem t101 {s : Sh} {x : Ext} (h : PreWO s x) : N.n101.eval (envIO s x) = F32.N.n89.eval (envI s) :=
  cg2 (t100 h) (t51 s x)
theorem t102 {s : Sh} {x : Ext} (h : PreWO s x) : N.n102.eval (envIO s x) = F32.N.n90.eval (envI s) :=
  cg2 (t98 h) (t101 h)
theorem t103 {s : Sh} {x : Ext} (h : PreWO s x) : N.n103.eval (envIO s x) = F32.N.n91.eval (envI s) :=
  cg2 (t76 h) (t37 s x)
theorem t104 {s : Sh} {x : Ext} (h : PreWO s x) : N.n104.eval (envIO s x) = F32.N.n92.eval (envI s) :=
  cg2 (t62 h) (t37 s x)
theorem t105 {s : Sh} {x : Ext} (h : PreWO s x) : N.n105.eval (envIO s x) = F32.N.n93.eval (envI s) :=
  cg2 (t73 h) (t37 s x)
theorem t106 {s : Sh} {x : Ext} (h : PreWO s x) : N.n106.eval (envIO s x) = F32.N.n94.eval (envI s) :=
  cg2 (t76 h) (t1 s x)
theorem t107 {s : Sh} {x : Ext} (h : PreWO s x) : N.n107.eval (envIO s x) = F32.N.n95.eval (envI s) :=
  cg2 (t76 h) (t63 s x)
theorem t108 {s : Sh} {x : Ext} (h : PreWO s x) : N.n108.eval (envIO s x) = F32.N.n96.eval (envI s) :=
  cg2 (t62 h) (t63 s x)
theorem t109 {s : Sh} {x : Ext} (h : PreWO s x) : N.n109.eval (envIO s x) = F32.N.n97.eval (envI s) :=
  cg2 (t73 h) (t63 s x)

theorem e6 {s : Sh} {x : Ext} (h : PreT s) : N.n6.eval (envIO s x) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s x).trans (F32.e6 h)
theorem e53 {s : Sh} {x : Ext} (h : PreWO s x) : N.n53.eval (envIO s x) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  (t53 h).trans (F32.e45 h.toPreW)
theorem e62 {s : Sh} {x : Ext} (h : PreWO s x) : N.n62.eval (envIO s x) = some (s.A + 16 * s.r) :=
  (t62 h).trans (F32.e52 h.toPreW)
theorem e65 {s : Sh} {x : Ext} (h : PreWO s x) : N.n65.eval (envIO s x) = some 0 :=
  (t65 h).trans (F32.e55 h.toPreW)
theorem e73 {s : Sh} {x : Ext} (h : PreWO s x) : N.n73.eval (envIO s x) = some (s.B + 16 * s.r) :=
  (t73 h).trans (F32.e61 h.toPreW)
theorem e75 {s : Sh} {x : Ext} (h : PreWO s x) : N.n75.eval (envIO s x) = some 0 :=
  (t75 h).trans (F32.e63 h.toPreW)
theorem e76 {s : Sh} {x : Ext} (h : PreWO s x) : N.n76.eval (envIO s x) = some (s.P + 16 * s.r) :=
  (t76 h).trans (F32.e64 h.toPreW)
theorem e79 {s : Sh} {x : Ext} (h : PreWO s x) : N.n79.eval (envIO s x) = some (s.P + 16 * s.r) :=
  (t79 h).trans (F32.e67 h.toPreW)
theorem e80 {s : Sh} {x : Ext} (h : PreWO s x) : N.n80.eval (envIO s x) = some ((s.P + 16 * s.r) + 4) :=
  (t80 h).trans (F32.e68 h.toPreW)
theorem e81 {s : Sh} {x : Ext} (h : PreWO s x) : N.n81.eval (envIO s x) = some ((s.P + 16 * s.r) + 8) :=
  (t81 h).trans (F32.e69 h.toPreW)
theorem e82 {s : Sh} {x : Ext} (h : PreWO s x) : N.n82.eval (envIO s x) = some ((s.P + 16 * s.r) + 12) :=
  (t82 h).trans (F32.e70 h.toPreW)
theorem e83 {s : Sh} {x : Ext} (h : PreWO s x) : N.n83.eval (envIO s x) = some ((s.A + 16 * s.r) + 8) :=
  (t83 h).trans (F32.e71 h.toPreW)
theorem e84 {s : Sh} {x : Ext} (h : PreWO s x) : N.n84.eval (envIO s x) = some ((s.B + 16 * s.r) + 8) :=
  (t84 h).trans (F32.e72 h.toPreW)
theorem e86 {s : Sh} {x : Ext} (h : PreWO s x) : N.n86.eval (envIO s x) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  (t86 h).trans (F32.e74 h.toPreW)
theorem e91 {s : Sh} {x : Ext} (h : PreWO s x) : N.n91.eval (envIO s x) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  (t91 h).trans (F32.e79 h.toPreW)
theorem e96 {s : Sh} {x : Ext} (h : PreWO s x) : N.n96.eval (envIO s x) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  (t96 h).trans (F32.e84 h.toPreW)
theorem e102 {s : Sh} {x : Ext} (h : PreWO s x) : N.n102.eval (envIO s x) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  (t102 h).trans (F32.e90 h.toPreW)
theorem e103 {s : Sh} {x : Ext} (h : PreWO s x) : N.n103.eval (envIO s x) = some ((s.P + 16 * s.r) + 4) :=
  (t103 h).trans (F32.e91 h.toPreW)
theorem e104 {s : Sh} {x : Ext} (h : PreWO s x) : N.n104.eval (envIO s x) = some ((s.A + 16 * s.r) + 4) :=
  (t104 h).trans (F32.e92 h.toPreW)
theorem e105 {s : Sh} {x : Ext} (h : PreWO s x) : N.n105.eval (envIO s x) = some ((s.B + 16 * s.r) + 4) :=
  (t105 h).trans (F32.e93 h.toPreW)
theorem e106 {s : Sh} {x : Ext} (h : PreWO s x) : N.n106.eval (envIO s x) = some ((s.P + 16 * s.r) + 8) :=
  (t106 h).trans (F32.e94 h.toPreW)
theorem e107 {s : Sh} {x : Ext} (h : PreWO s x) : N.n107.eval (envIO s x) = some ((s.P + 16 * s.r) + 12) :=
  (t107 h).trans (F32.e95 h.toPreW)
theorem e108 {s : Sh} {x : Ext} (h : PreWO s x) : N.n108.eval (envIO s x) = some ((s.A + 16 * s.r) + 12) :=
  (t108 h).trans (F32.e96 h.toPreW)
theorem e109 {s : Sh} {x : Ext} (h : PreWO s x) : N.n109.eval (envIO s x) = some ((s.B + 16 * s.r) + 12) :=
  (t109 h).trans (F32.e97 h.toPreW)
theorem e26 {s : Sh} {x : Ext} (h : PreT s) : N.n26.eval (envIO s x) = some s.q :=
  (t26 s x).trans (F32.e26 h)

end Sol.F32O
