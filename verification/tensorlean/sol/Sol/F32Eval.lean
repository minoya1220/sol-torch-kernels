import Sol.F32Nodes
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the fp32 two-input kernel's integer terms, for symbolic shapes

`envI s` is a thread's integer environment: CTA `cx`, thread `tid`, and the launch's parameters.
Each lemma gives one term's value under the launch preconditions.
-/

namespace Sol.F32
open N

structure Sh where
  cx : ℤ
  tid : ℤ
  a : ℤ
  b : ℤ
  o : ℤ
  n : ℤ
  W : ℤ
  T : ℤ
  sa : ℤ
  sb : ℤ
  so : ℤ

def envI (s : Sh) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some s.a
  | .param 8 .w64 => some s.b
  | .param 16 .w64 => some s.o
  | .param 24 .w32 => some s.n
  | .param 28 .w32 => some s.W
  | .param 32 .w32 => some s.T
  | .param 40 .w32 => some s.sa
  | .param 44 .w32 => some s.sb
  | .param 48 .w32 => some s.so
  | _ => none

def Sh.t (s : Sh) : ℤ := 256 * s.cx + s.tid
def Sh.q (s : Sh) : ℤ := s.t / s.W
def Sh.r (s : Sh) : ℤ := s.t % s.W

/-- What every thread needs: its index and the thread count fit, the window count is positive. -/
structure PreT (s : Sh) : Prop where
  tid0 : 0 ≤ s.tid
  tid1 : s.tid < 256
  cx0 : 0 ≤ s.cx
  t1 : s.t < 2 ^ 31
  T0 : 0 ≤ s.T
  T1 : s.T < 2 ^ 31
  W1 : 1 ≤ s.W
  W2 : 8 * s.W < 2 ^ 31

open IntEval

/-- What a thread with work needs: pointers and strides aligned, everything fits. -/
structure PreW (s : Sh) : Prop extends PreT s where
  tT : s.t < s.T
  n0 : 0 ≤ s.n
  n1 : s.n < 2 ^ 31
  sa0 : 0 ≤ s.sa
  sb0 : 0 ≤ s.sb
  so0 : 0 ≤ s.so
  sa4 : s.sa % 4 = 0
  sb4 : s.sb % 4 = 0
  so4 : s.so % 4 = 0
  a0 : 0 ≤ s.a
  b0 : 0 ≤ s.b
  o0 : 0 ≤ s.o
  a16 : s.a % 16 = 0
  b16 : s.b % 16 = 0
  o16 : s.o % 16 = 0
  sa1 : s.sa < 2 ^ 31
  sb1 : s.sb < 2 ^ 31
  so1 : s.so < 2 ^ 31
  qa : s.q * s.sa < 2 ^ 31
  qb : s.q * s.sb < 2 ^ 31
  qo : s.q * s.so < 2 ^ 31
  aEnd : s.a + 4 * (s.q * s.sa) + 16 * s.W + 64 < 2 ^ 62
  bEnd : s.b + 4 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62
  oEnd : s.o + 4 * (s.q * s.so) + 16 * s.W + 64 < 2 ^ 62

theorem qW {s : Sh} (h : PreT s) :
    0 ≤ s.q ∧ s.q * s.W ≤ s.t ∧ s.t = s.q * s.W + s.r ∧ 0 ≤ s.r ∧ s.r < s.W ∧ s.q ≤ s.t ∧ 0 ≤ s.t ∧
      0 ≤ s.q * s.W :=
  divFacts (by have := h.cx0; have := h.tid0; unfold Sh.t; omega) h.W1

/-! The thread's item `t`, its row `q` and its window `r`. -/

theorem e4 {s : Sh} (h : PreT s) : n4.eval (envI s) = some s.t := tT_eval rfl rfl h.cx0 h.tid0 h.tid1 h.t1

theorem row {s : Sh} (h : PreT s) : n12.eval (envI s) = some s.q ∧ n13.eval (envI s) = some (s.q * s.W) ∧
    n14.eval (envI s) = some s.r ∧ n26.eval (envI s) = some s.q :=
  have := h.W2
  row_eval (off := 28) (e4 h) (wT_eval rfl h.W1 (by omega)) (qW h).2.2.2.2.2.2.1 h.t1 h.W1 (by omega)

theorem e6 {s : Sh} (h : PreT s) : n6.eval (envI s) = some (if s.T ≤ s.t then 1 else 0) := by
  have := h.t1; have := h.T0; have := h.T1; have := qW h; node h []

/-! The rows' first bytes. -/

def Sh.P (s : Sh) : ℤ := s.o + 4 * (s.q * s.so)
def Sh.A (s : Sh) : ℤ := s.a + 4 * (s.q * s.sa)
def Sh.B (s : Sh) : ℤ := s.b + 4 * (s.q * s.sb)

/-- Facts about the row pointers used below. -/
theorem ptrFacts {s : Sh} (h : PreW s) :
    0 ≤ s.P ∧ s.P + 16 * s.W + 64 < 2 ^ 62 ∧ s.P % 16 = 0 ∧
    0 ≤ s.A ∧ s.A + 16 * s.W + 64 < 2 ^ 62 ∧ s.A % 16 = 0 ∧
    0 ≤ s.B ∧ s.B + 16 * s.W + 64 < 2 ^ 62 ∧ s.B % 16 = 0 ∧ 1 ≤ s.W := by
  have hT := h.toPreT; have hqq := qW hT
  have h1 := Int.mul_nonneg hqq.1 h.so0; have h2 := Int.mul_nonneg hqq.1 h.sa0
  have h3 := Int.mul_nonneg hqq.1 h.sb0
  have m1 : (s.q * s.so) % 4 = 0 := by
    obtain ⟨k, hk⟩ : (4 : ℤ) ∣ s.so := Int.dvd_of_emod_eq_zero h.so4
    rw [hk]; rw [show s.q * (4 * k) = 4 * (s.q * k) by ring]; simp
  have m2 : (s.q * s.sa) % 4 = 0 := by
    obtain ⟨k, hk⟩ : (4 : ℤ) ∣ s.sa := Int.dvd_of_emod_eq_zero h.sa4
    rw [hk]; rw [show s.q * (4 * k) = 4 * (s.q * k) by ring]; simp
  have m3 : (s.q * s.sb) % 4 = 0 := by
    obtain ⟨k, hk⟩ : (4 : ℤ) ∣ s.sb := Int.dvd_of_emod_eq_zero h.sb4
    rw [hk]; rw [show s.q * (4 * k) = 4 * (s.q * k) by ring]; simp
  have := h.o16; have := h.a16; have := h.b16; have := h.oEnd; have := h.aEnd; have := h.bEnd
  have := h.o0; have := h.a0; have := h.b0; have := hT.W1
  unfold Sh.P Sh.A Sh.B
  omega

theorem rFacts {s : Sh} (h : PreW s) : 0 ≤ s.r ∧ s.r < s.W := by
  have hq := qW h.toPreT; exact ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩

theorem e31 {s : Sh} (h : PreW s) : n31.eval (envI s) = some s.P :=
  rowPtr_eval rfl (row h.toPreT).2.2.2 rfl rfl (qW h.toPreT).1 h.so0 h.so1 h.qo h.o0
    (by have := h.oEnd; have := h.W1; omega) (by norm_num) (by have := h.t1; have := qW h.toPreT; omega)
theorem e50 {s : Sh} (h : PreW s) : n50.eval (envI s) = some s.A :=
  rowPtr_eval rfl (row h.toPreT).2.2.2 rfl rfl (qW h.toPreT).1 h.sa0 h.sa1 h.qa h.a0
    (by have := h.aEnd; have := h.W1; omega) (by norm_num) (by have := h.t1; have := qW h.toPreT; omega)
theorem e60 {s : Sh} (h : PreW s) : n60.eval (envI s) = some s.B :=
  rowPtr_eval rfl (row h.toPreT).2.2.2 rfl rfl (qW h.toPreT).1 h.sb0 h.sb1 h.qb h.b0
    (by have := h.bEnd; have := h.W1; omega) (by norm_num) (by have := h.t1; have := qW h.toPreT; omega)

/-- What the bounds below need: the rows' first bytes, the window, and the row length. -/
theorem facts {s : Sh} (h : PreW s) : (0 ≤ s.P ∧ s.P + 16 * s.W + 64 < 2 ^ 62 ∧ s.P % 16 = 0 ∧
    0 ≤ s.A ∧ s.A + 16 * s.W + 64 < 2 ^ 62 ∧ s.A % 16 = 0 ∧
    0 ≤ s.B ∧ s.B + 16 * s.W + 64 < 2 ^ 62 ∧ s.B % 16 = 0 ∧ 1 ≤ s.W) ∧ (0 ≤ s.r ∧ s.r < s.W) ∧
    8 * s.W < 2 ^ 31 ∧ 0 ≤ s.n ∧ s.n < 2 ^ 31 :=
  ⟨ptrFacts h, rFacts h, h.W2, h.n0, h.n1⟩

/-! The output pointer rounded down to its own alignment, so the correction `n38` is 0. -/

theorem e14 {s : Sh} (h : PreW s) : n14.eval (envI s) = some s.r := (row h.toPreT).2.2.1
node_values (h : PreW s) using facts
  | n16 = 4 * s.r
  | n17 = 4 * s.r
  | n32 = s.P / 4
  | n34 = 0
  | n35 = s.P / 4
  | n37 = s.P / 4
  | n38 = 0

/-! Window `r` holds elements `4 r` to `4 r + 3`; it is full when `4 r + 4 ≤ n`. -/

node_values (h : PreW s) using facts
  | n39 = 4 * s.r
  | n43 = s.n
  | n40 = 0
  | n41 = 4 * s.r + 4
  | n44 = if s.n < 4 * s.r + 4 then 1 else 0
  | n45 = if s.n < 4 * s.r + 4 then 1 else 0

/-! The window's addresses. -/

node_values (h : PreW s) using facts
  | n51 = 16 * s.r
  | n52 = s.A + 16 * s.r
  | n61 = s.B + 16 * s.r
  | n64 = s.P + 16 * s.r
  | n54 = 0
  | n55 = 0
  | n62 = 0
  | n63 = 0
  | n65 = s.P + 16 * s.r + 12
  | n67 = s.P + 16 * s.r
  | n68 = s.P + 16 * s.r + 4
  | n69 = s.P + 16 * s.r + 8
  | n70 = s.P + 16 * s.r + 12
  | n71 = s.A + 16 * s.r + 8
  | n72 = s.B + 16 * s.r + 8
  | n91 = s.P + 16 * s.r + 4
  | n92 = s.A + 16 * s.r + 4
  | n93 = s.B + 16 * s.r + 4
  | n94 = s.P + 16 * s.r + 8
  | n95 = s.P + 16 * s.r + 12
  | n96 = s.A + 16 * s.r + 12
  | n97 = s.B + 16 * s.r + 12

/-! The tail's tests: element `4 r + j` is past the row's end. -/

node_values (h : PreW s) using facts
  | n73 = if s.n ≤ 4 * s.r then 1 else 0
  | n74 = if s.n ≤ 4 * s.r then 1 else 0
  | n76 = 0
  | n77 = 4 * s.r + 1
  | n78 = if s.n ≤ 4 * s.r + 1 then 1 else 0
  | n79 = if s.n ≤ 4 * s.r + 1 then 1 else 0
  | n81 = 0
  | n82 = 4 * s.r + 2
  | n83 = if s.n ≤ 4 * s.r + 2 then 1 else 0
  | n84 = if s.n ≤ 4 * s.r + 2 then 1 else 0
  | n86 = 0
  | n88 = 4 * s.r + 3
  | n89 = if s.n ≤ 4 * s.r + 3 then 1 else 0
  | n90 = if s.n ≤ 4 * s.r + 3 then 1 else 0

end Sol.F32
