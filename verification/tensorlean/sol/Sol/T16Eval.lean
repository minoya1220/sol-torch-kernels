import Sol.T16Nodes
import Sol.IntEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the bf16 and fp16 three-input kernels' integer terms, for symbolic shapes

`envI s` is a thread's integer environment: CTA `cx`, thread `tid`, and the launch's parameters.
Each lemma gives one term's value under the launch preconditions.
-/

namespace Sol.T16
open N

structure Sh where
  cx : ℤ
  tid : ℤ
  a : ℤ
  b : ℤ
  e : ℤ
  o : ℤ
  n : ℤ
  W : ℤ
  T : ℤ
  sa : ℤ
  sb : ℤ
  se : ℤ
  so : ℤ

def envI (s : Sh) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some s.a
  | .param 8 .w64 => some s.b
  | .param 16 .w64 => some s.e
  | .param 24 .w64 => some s.o
  | .param 32 .w32 => some s.n
  | .param 36 .w32 => some s.W
  | .param 40 .w32 => some s.T
  | .param 48 .w32 => some s.sa
  | .param 52 .w32 => some s.sb
  | .param 56 .w32 => some s.se
  | .param 60 .w32 => some s.so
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
  se0 : 0 ≤ s.se
  so0 : 0 ≤ s.so
  sa8 : s.sa % 8 = 0
  sb8 : s.sb % 8 = 0
  se8 : s.se % 8 = 0
  so8 : s.so % 8 = 0
  a0 : 0 ≤ s.a
  b0 : 0 ≤ s.b
  e0 : 0 ≤ s.e
  o0 : 0 ≤ s.o
  a16 : s.a % 16 = 0
  b16 : s.b % 16 = 0
  e16 : s.e % 16 = 0
  o16 : s.o % 16 = 0
  sa1 : s.sa < 2 ^ 31
  sb1 : s.sb < 2 ^ 31
  se1 : s.se < 2 ^ 31
  so1 : s.so < 2 ^ 31
  qa : s.q * s.sa < 2 ^ 31
  qb : s.q * s.sb < 2 ^ 31
  qe : s.q * s.se < 2 ^ 31
  qo : s.q * s.so < 2 ^ 31
  aEnd : s.a + 2 * (s.q * s.sa) + 16 * s.W + 64 < 2 ^ 62
  bEnd : s.b + 2 * (s.q * s.sb) + 16 * s.W + 64 < 2 ^ 62
  eEnd : s.e + 2 * (s.q * s.se) + 16 * s.W + 64 < 2 ^ 62
  oEnd : s.o + 2 * (s.q * s.so) + 16 * s.W + 64 < 2 ^ 62

macro "bnd" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;> (try simp only [Width.bits]) <;> (try norm_num) <;> omega))

theorem e2 {s : Sh} (h : PreT s) : n2.eval (envI s) = some (256 * s.cx) := by
  have := h.t1; have := h.tid0; have := h.cx0; unfold Sh.t at *
  rw [show n2 = .app2 (.shl ⟨.b, .w32⟩) n0 (.const ((8 : ℕ) : ℤ)) from rfl,
    eval_app2 (eval_var _) (eval_const _), ev_shl 8 (by decide) (by bnd)]
  ring_nf

theorem e4 {s : Sh} (h : PreT s) : n4.eval (envI s) = some s.t := by
  have h1 := h.t1; have h2 := h.tid0; have h3 := h.tid1; have h4 := h.cx0; unfold Sh.t at *
  have hf : (Full .w32 (256 * s.cx)) := by bnd
  have hf2 : (Full .w32 s.tid) := by bnd
  rw [show n4 = .app2 (.ibin .or ⟨.b, .w32⟩) n2 n3 from rfl, eval_app2 (e2 h) (eval_var _)]
  simp only [Fn2.eval, IBin.eval, ITy.read, show ¬ (Basic.b = Basic.s) by decide, ↓reduceIte,
    Option.map_some, bitsOf_full hf, bitsOf_full hf2]
  have hor : (256 * s.cx).toNat ||| s.tid.toNat = 256 * s.cx.toNat + s.tid.toNat := by
    rw [show (256 : ℤ) * s.cx = ((256 * s.cx.toNat : ℕ) : ℤ) by push_cast; rw [Int.toNat_of_nonneg h4]]
    rw [Int.toNat_natCast]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 8) (by omega) s.cx.toNat).symm
  rw [hor]; push_cast
  rw [Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h2]
  rw [Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; norm_num; omega)]

theorem e6 {s : Sh} (h : PreT s) : n6.eval (envI s) = some (if s.T ≤ s.t then 1 else 0) := by
  have := h.t1; have := h.tid0; have := h.cx0; have := h.T0; have := h.T1; unfold Sh.t at *
  rw [show n6 = .app2 (.setp .ge ⟨.s, .w32⟩) n4 n5 from rfl, eval_app2 (e4 h) (eval_var _)]
  rw [ev_setp (by unfold Sh.t; bnd) (by bnd)]
  simp [Cmp.eval]; rfl

theorem e9 {s : Sh} (h : PreT s) : n9.eval (envI s) = some s.W := by
  have := h.W1; have := h.W2
  have hW : Full .w32 s.W := by bnd
  have hK : Full .w32 (2 ^ 31 - 1) := by bnd
  rw [show n9 = .app2 (.ibin .and ⟨.b, .w32⟩) (.var (.param 36 .w32)) (.const (2 ^ 31 - 1)) from rfl,
    eval_app2 (eval_var _) (eval_const _), ev_and_b hW hK]
  have hand : (s.W.toNat &&& (2 ^ 31 - 1 : ℤ).toNat) = s.W.toNat := by
    rw [show (2 ^ 31 - 1 : ℤ).toNat = 2 ^ 31 - 1 by norm_num]; exact nat_and_mask_low (by omega)
  rw [hand, Int.toNat_of_nonneg (by omega)]

theorem e11 {s : Sh} (h : PreT s) : n11.eval (envI s) = some s.W := by
  have := h.W1; have := h.W2
  rw [show n11 = .app2 (.ibin .max ⟨.s, .w32⟩) n9 (.const 1) from rfl, eval_app2 (e9 h) (eval_const _)]
  simp only [Fn2.eval, IBin.eval, Option.map_some]
  rw [read_half (by bnd), read_half (by bnd), max_eq_left (by omega), emod_full (by bnd)]

theorem e12 {s : Sh} (h : PreT s) : n12.eval (envI s) = some s.q := by
  have := h.t1; have := h.tid0; have := h.cx0; have := h.W1; have := h.W2; unfold Sh.t Sh.q at *
  rw [show n12 = .app2 (.ibin .div ⟨.s, .w32⟩) n4 n11 from rfl, eval_app2 (e4 h) (e11 h),
    ev_div (by unfold Sh.t; bnd) (by bnd) (by omega)]

theorem qW {s : Sh} (h : PreT s) :
    0 ≤ s.q ∧ s.q * s.W ≤ s.t ∧ s.t = s.q * s.W + s.r ∧ 0 ≤ s.r ∧ s.r < s.W ∧ s.q ≤ s.t ∧ 0 ≤ s.t ∧
      0 ≤ s.q * s.W := by
  have := h.t1; have := h.tid0; have := h.cx0; have := h.W1
  have ht : 0 ≤ s.t := by unfold Sh.t; omega
  refine ⟨Int.ediv_nonneg ht (by omega), Int.ediv_mul_le _ (by omega),
    (by have := Int.emod_add_ediv_mul s.t s.W; unfold Sh.q Sh.r; linarith),
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), Int.ediv_le_self _ ht, ht,
    Int.mul_nonneg (Int.ediv_nonneg ht (by omega)) (by omega)⟩

theorem e13 {s : Sh} (h : PreT s) : n13.eval (envI s) = some (s.q * s.W) := by
  have := h.t1; have := h.tid0; have := h.cx0; have := h.W1; have := h.W2; have hq := qW h
  have ht : 0 ≤ s.t := by unfold Sh.t; omega
  rw [show n13 = .app2 (.ibin .mulLo ⟨.s, .w32⟩) n12 n11 from rfl, eval_app2 (e12 h) (e11 h),
    ev_mulLo (by bnd) (by bnd) (by bnd)]

theorem e14 {s : Sh} (h : PreT s) : n14.eval (envI s) = some s.r := by
  have := h.t1; have := h.tid0; have := h.cx0; have := h.W1; have := h.W2; have hq := qW h
  have ht : 0 ≤ s.t := by unfold Sh.t; omega
  rw [show n14 = .app2 (.ibin .sub ⟨.s, .w32⟩) n4 n13 from rfl, eval_app2 (e4 h) (e13 h),
    ev_sub (by bnd) (by bnd) (by bnd)]
  congr 1; linarith

theorem e16 {s : Sh} (h : PreT s) : n16.eval (envI s) = some (8 * s.r) := by
  have := h.W1; have := h.W2; have hq := qW h
  rw [show n16 = .app2 (.shl ⟨.b, .w32⟩) n14 (.const ((3 : ℕ) : ℤ)) from rfl,
    eval_app2 (e14 h) (eval_const _), ev_shl 3 (by decide) (by bnd)]
  congr 1; ring

theorem e17 {s : Sh} (h : PreT s) : n17.eval (envI s) = some (8 * s.r) := by
  have := h.W1; have := h.W2; have hq := qW h
  rw [show n17 = .app1 (.cvt true .w32 true .w64 .w64) n16 from rfl,
    eval_app1 (e16 h) (by simp), ev_cvt_s32_s64 (by bnd)]


theorem e19 {s : Sh} (h : PreT s) : ∃ v, n19.eval (envI s) = some v ∧ Half .w32 v := by
  have := h.W1; have := h.W2; have hq := qW h; have := h.t1
  rw [show n19 = .app2 (.ibin .xor ⟨.b, .w32⟩) n11 n4 from rfl, eval_app2 (e11 h) (e4 h),
    ev_xor_b (by bnd) (by bnd)]
  refine ⟨_, rfl, ?_⟩
  have hx : s.W.toNat ^^^ s.t.toNat < 2 ^ 31 := Nat.xor_lt_two_pow (by omega) (by omega)
  have : ((s.W.toNat ^^^ s.t.toNat : ℕ) : ℤ) < 2 ^ 31 := by exact_mod_cast hx
  rw [Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; omega)]
  exact ⟨by positivity, by simp only [Width.bits]; omega⟩

theorem e21 {s : Sh} (h : PreT s) : n21.eval (envI s) = some 0 := by
  obtain ⟨v, hv, hh⟩ := e19 h
  rw [show n21 = .app2 (.setp .lt ⟨.s, .w32⟩) n19 (.const 0) from rfl, eval_app2 hv (eval_const _),
    ev_setp hh (by bnd)]
  simp [Cmp.eval]; exact hh.1

theorem e22 {s : Sh} (h : PreT s) : ∃ v, n22.eval (envI s) = some v := by
  rw [show n22 = .app2 (.setp .ne ⟨.b, .w32⟩) n4 n13 from rfl, eval_app2 (e4 h) (e13 h)]
  exact ⟨_, rfl⟩

theorem e23 {s : Sh} (h : PreT s) : n23.eval (envI s) = some 0 := by
  obtain ⟨v, hv⟩ := e22 h
  rw [show n23 = .app2 (.pbin .and) n21 n22 from rfl, eval_app2 (e21 h) hv]
  simp [Fn2.eval]

theorem e25 {s : Sh} (h : PreT s) : n25.eval (envI s) = some 0 := by
  rw [show n25 = .app3 .selp n23 (.const 4294967295) (.const 0) from rfl]
  simp [SymTerm.eval, e23 h, Fn3.eval]

theorem e26 {s : Sh} (h : PreT s) : n26.eval (envI s) = some s.q := by
  have := h.W1; have hq := qW h; have := h.t1
  rw [show n26 = .app2 (.ibin .add ⟨.s, .w32⟩) n12 n25 from rfl, eval_app2 (e12 h) (e25 h),
    ev_add (by bnd) (by bnd) (by bnd)]
  simp

/-- A pointer plus twice the row offset: `base + 2 * (q * stride)` (64-bit). -/
theorem rowPtr {s : Sh} (h : PreW s) {nS nM nW nP : SymTerm} {base stride : ℤ} {sOff pOff : Nat}
    (hS : nS = .var (.param sOff .w32)) (hSv : envI s (.param sOff .w32) = some stride)
    (hM : nM = .app2 (.ibin .mulLo ⟨.s, .w32⟩) n26 nS)
    (hW : nW = .app2 (.mulWide ⟨.s, .w32⟩) nM (.const 2))
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param pOff .w64)) nW)
    (hPv : envI s (.param pOff .w64) = some base)
    (hs0 : 0 ≤ stride) (hs1 : stride < 2 ^ 31) (hq : s.q * stride < 2 ^ 31) (hb0 : 0 ≤ base)
    (hend : base + 2 * (s.q * stride) + 16 * s.W + 64 < 2 ^ 62) :
    nM.eval (envI s) = some (s.q * stride) ∧ nP.eval (envI s) = some (base + 2 * (s.q * stride)) := by
  have hT := h.toPreT; have := hT.W1; have := hT.W2; have hqq := qW hT; have := hT.t1
  have hqs : 0 ≤ s.q * stride := Int.mul_nonneg hqq.1 hs0
  have hSe : nS.eval (envI s) = some stride := by rw [hS]; exact hSv
  have hMe : nM.eval (envI s) = some (s.q * stride) := by
    rw [hM, eval_app2 (e26 hT) hSe, ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hWe : nW.eval (envI s) = some (s.q * stride * 2) := by
    rw [hW, eval_app2 hMe (eval_const _), ev_mulWide32 rfl (by bnd) (by bnd) (by bnd)]
  refine ⟨hMe, ?_⟩
  rw [hP, eval_app2 (by rw [eval_var]; exact hPv) hWe, ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring


def Sh.P (s : Sh) : ℤ := s.o + 2 * (s.q * s.so)
def Sh.A (s : Sh) : ℤ := s.a + 2 * (s.q * s.sa)
def Sh.B (s : Sh) : ℤ := s.b + 2 * (s.q * s.sb)
def Sh.C (s : Sh) : ℤ := s.e + 2 * (s.q * s.se)

theorem e31 {s : Sh} (h : PreW s) : n31.eval (envI s) = some s.P :=
  (rowPtr h (nS := n27) (nM := n28) (nW := n30) (nP := n31) (sOff := 60) (pOff := 24) rfl rfl rfl rfl rfl rfl
    h.so0 h.so1 h.qo h.o0 h.oEnd).2

theorem e52 {s : Sh} (h : PreW s) : n52.eval (envI s) = some s.A :=
  (rowPtr h (nS := n49) (nM := n50) (nW := n51) (nP := n52) (sOff := 48) (pOff := 0) rfl rfl rfl rfl rfl rfl
    h.sa0 h.sa1 h.qa h.a0 h.aEnd).2

theorem e62 {s : Sh} (h : PreW s) : n62.eval (envI s) = some s.B :=
  (rowPtr h (nS := n59) (nM := n60) (nW := n61) (nP := n62) (sOff := 52) (pOff := 8) rfl rfl rfl rfl rfl rfl
    h.sb0 h.sb1 h.qb h.b0 h.bEnd).2

theorem e70 {s : Sh} (h : PreW s) : n70.eval (envI s) = some s.C :=
  (rowPtr h (nS := n67) (nM := n68) (nW := n69) (nP := n70) (sOff := 56) (pOff := 16) rfl rfl rfl rfl rfl rfl
    h.se0 h.se1 h.qe h.e0 h.eEnd).2

/-- Facts about the third input's row pointer. -/
theorem ptrFactsC {s : Sh} (h : PreW s) :
    0 ≤ s.C ∧ s.C + 16 * s.W + 64 < 2 ^ 62 ∧ s.C % 16 = 0 := by
  have hT := h.toPreT; have hqq := qW hT
  have h4 := Int.mul_nonneg hqq.1 h.se0
  have m4 : (s.q * s.se) % 8 = 0 := by
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ s.se := Int.dvd_of_emod_eq_zero h.se8
    rw [hk]; rw [show s.q * (8 * k) = 8 * (s.q * k) by ring]; simp
  have := h.e16; have := h.eEnd; have := h.e0; have := hT.W1
  unfold Sh.C
  omega

/-- Facts about the row pointers used below. -/
theorem ptrFacts {s : Sh} (h : PreW s) :
    0 ≤ s.P ∧ s.P + 16 * s.W + 64 < 2 ^ 62 ∧ s.P % 16 = 0 ∧
    0 ≤ s.A ∧ s.A + 16 * s.W + 64 < 2 ^ 62 ∧ s.A % 16 = 0 ∧
    0 ≤ s.B ∧ s.B + 16 * s.W + 64 < 2 ^ 62 ∧ s.B % 16 = 0 ∧ 1 ≤ s.W := by
  have hT := h.toPreT; have hqq := qW hT
  have h1 := Int.mul_nonneg hqq.1 h.so0; have h2 := Int.mul_nonneg hqq.1 h.sa0
  have h3 := Int.mul_nonneg hqq.1 h.sb0
  have m1 : (s.q * s.so) % 8 = 0 := by
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ s.so := Int.dvd_of_emod_eq_zero h.so8
    rw [hk]; rw [show s.q * (8 * k) = 8 * (s.q * k) by ring]; simp
  have m2 : (s.q * s.sa) % 8 = 0 := by
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ s.sa := Int.dvd_of_emod_eq_zero h.sa8
    rw [hk]; rw [show s.q * (8 * k) = 8 * (s.q * k) by ring]; simp
  have m3 : (s.q * s.sb) % 8 = 0 := by
    obtain ⟨k, hk⟩ : (8 : ℤ) ∣ s.sb := Int.dvd_of_emod_eq_zero h.sb8
    rw [hk]; rw [show s.q * (8 * k) = 8 * (s.q * k) by ring]; simp
  have := h.o16; have := h.a16; have := h.b16; have := h.oEnd; have := h.aEnd; have := h.bEnd
  have := h.o0; have := h.a0; have := h.b0; have := hT.W1
  unfold Sh.P Sh.A Sh.B
  omega

theorem e32 {s : Sh} (h : PreW s) : n32.eval (envI s) = some (s.P / 2) := by
  have hp := ptrFacts h
  rw [show n32 = .app2 (.shr ⟨.s, .w64⟩) n31 (.const ((1 : ℕ) : ℤ)) from rfl, eval_app2 (e31 h) (eval_const _),
    ev_shr 1 (by decide) (by bnd)]
  norm_num

theorem e34 {s : Sh} (h : PreW s) : n34.eval (envI s) = some 0 := by
  have hp := ptrFacts h
  rw [show n34 = .app2 (.shr ⟨.s, .w64⟩) n31 (.const ((63 : ℕ) : ℤ)) from rfl, eval_app2 (e31 h) (eval_const _),
    ev_shr 63 (by decide) (by bnd)]
  congr 1; apply Int.ediv_eq_zero_of_lt hp.1; omega

theorem e36 {s : Sh} (h : PreW s) : n36.eval (envI s) = some 0 := by
  rw [show n36 = .app2 (.shr ⟨.u, .w64⟩) n34 (.const ((61 : ℕ) : ℤ)) from rfl, eval_app2 (e34 h) (eval_const _),
    ev_shr 61 (by decide) (by bnd)]
  norm_num

theorem e37 {s : Sh} (h : PreW s) : n37.eval (envI s) = some (s.P / 2) := by
  have hp := ptrFacts h
  rw [show n37 = .app2 (.ibin .add ⟨.s, .w64⟩) n32 n36 from rfl, eval_app2 (e32 h) (e36 h),
    ev_add (by bnd) (by bnd) (by bnd)]
  simp

theorem e39 {s : Sh} (h : PreW s) : n39.eval (envI s) = some (s.P / 2) := by
  have hp := ptrFacts h
  rw [show n39 = .app2 (.ibin .and ⟨.b, .w64⟩) n37 (.const (2 ^ 64 - 8)) from rfl,
    eval_app2 (e37 h) (eval_const _), ev_and_b (by bnd) (by bnd)]
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (s.P / 2).toNat = 8 * y := ⟨(s.P / 2).toNat / 8, by omega⟩
  have hyb : y < 2 ^ 61 := by omega
  have hm : ((2 : ℤ) ^ 64 - 8).toNat = 2 ^ 3 * (2 ^ 61 - 1) := by norm_num
  rw [hy, hm, show (8 : ℕ) = 2 ^ 3 by norm_num, nat_and_clear_low hyb]
  push_cast
  have h8 : ((8 * y : ℕ) : ℤ) = s.P / 2 := by rw [← hy, Int.toNat_of_nonneg (by omega)]
  push_cast at h8; rw [h8]

theorem e40 {s : Sh} (h : PreW s) : n40.eval (envI s) = some 0 := by
  have hp := ptrFacts h
  rw [show n40 = .app2 (.ibin .sub ⟨.s, .w64⟩) n39 n32 from rfl, eval_app2 (e39 h) (e32 h),
    ev_sub (by bnd) (by bnd) (by bnd)]
  simp

theorem e41 {s : Sh} (h : PreW s) : n41.eval (envI s) = some (8 * s.r) := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT
  rw [show n41 = .app2 (.ibin .add ⟨.s, .w64⟩) n17 n40 from rfl, eval_app2 (e17 hT) (e40 h),
    ev_add (by bnd) (by bnd) (by bnd)]
  simp

theorem e45 {s : Sh} (h : PreW s) : n45.eval (envI s) = some s.n := by
  have := h.n0; have := h.n1
  rw [show n45 = .app1 (.cvt true .w32 true .w64 .w64) (.var (.param 32 .w32)) from rfl,
    eval_app1 (eval_var _) (by simp), ev_cvt_s32_s64 (by bnd)]

theorem e42 {s : Sh} (h : PreW s) : n42.eval (envI s) = some 0 := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT
  rw [show n42 = .app2 (.setp .lt ⟨.s, .w64⟩) n41 (.const 0) from rfl, eval_app2 (e41 h) (eval_const _),
    ev_setp (by bnd) (by bnd)]
  simp [Cmp.eval]; omega

theorem e47 {s : Sh} (h : PreW s) : n47.eval (envI s) = some (if s.n < 8 * s.r + 8 then 1 else 0) := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT; have := h.n0; have := h.n1
  have e42 := e42 h
  have e43 : n43.eval (envI s) = some (8 * s.r + 8) := by
    rw [show n43 = .app2 (.ibin .add ⟨.s, .w64⟩) n41 (.const 8) from rfl, eval_app2 (e41 h) (eval_const _),
      ev_add (by bnd) (by bnd) (by bnd)]
  have e46 : n46.eval (envI s) = some (if s.n < 8 * s.r + 8 then 1 else 0) := by
    rw [show n46 = .app2 (.setp .gt ⟨.s, .w64⟩) n43 n45 from rfl, eval_app2 e43 (e45 h),
      ev_setp (by bnd) (by bnd)]
    simp [Cmp.eval]
  rw [show n47 = .app2 (.pbin .or) n42 n46 from rfl, eval_app2 e42 e46]
  split_ifs <;> simp [Fn2.eval]


theorem addc64 {env : Var → Option ℤ} {k : Basic} {nA nB : SymTerm} {x c : ℤ}
    (hB : nB = .app2 (.ibin .add ⟨k, .w64⟩) nA (.const c)) (hA : nA.eval env = some x)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x + c < 2 ^ 63) : nB.eval env = some (x + c) := by
  rw [hB, eval_app2 hA (eval_const _), ev_add (by bnd) (by bnd) (by bnd)]

theorem add64 {env : Var → Option ℤ} {k : Basic} {nA nC nB : SymTerm} {x y : ℤ}
    (hB : nB = .app2 (.ibin .add ⟨k, .w64⟩) nA nC) (hA : nA.eval env = some x) (hC : nC.eval env = some y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y < 2 ^ 63) : nB.eval env = some (x + y) := by
  rw [hB, eval_app2 hA hC, ev_add (by bnd) (by bnd) (by bnd)]

theorem e53 {s : Sh} (h : PreW s) : n53.eval (envI s) = some (16 * s.r) := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT
  rw [show n53 = .app2 (.shl ⟨.b, .w64⟩) n41 (.const ((1 : ℕ) : ℤ)) from rfl, eval_app2 (e41 h) (eval_const _),
    ev_shl 1 (by decide) (by bnd)]
  congr 1; ring

theorem rFacts {s : Sh} (h : PreW s) : 0 ≤ s.r ∧ s.r < s.W := by
  have hq := qW h.toPreT; exact ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩

theorem e54 {s : Sh} (h : PreW s) : n54.eval (envI s) = some (s.A + 16 * s.r) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact add64 rfl (e52 h) (e53 h) (by omega) (by omega) (by omega)

theorem e63 {s : Sh} (h : PreW s) : n63.eval (envI s) = some (s.B + 16 * s.r) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact add64 rfl (e62 h) (e53 h) (by omega) (by omega) (by omega)

theorem e74 {s : Sh} (h : PreW s) : n74.eval (envI s) = some (s.P + 16 * s.r) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact add64 rfl (e31 h) (e53 h) (by omega) (by omega) (by omega)

theorem aligned_ne {env : Var → Option ℤ} {nA nM nG : SymTerm} {x : ℤ}
    (hM : nM = .app2 (.ibin .and ⟨.b, .w64⟩) nA (.const 14)) (hG : nG = .app2 (.setp .ne ⟨.b, .w64⟩) nM (.const 0))
    (hA : nA.eval env = some x) (hx : 0 ≤ x) (hx2 : x < 2 ^ 62) (h16 : x % 16 = 0) :
    nG.eval env = some 0 := by
  have hM' : nM.eval env = some 0 := by
    rw [hM, eval_app2 hA (eval_const _), ev_and_b (by bnd) (by bnd)]
    have : x.toNat % 16 = 0 := by omega
    rw [show (14 : ℤ).toNat = 14 from rfl, nat_and_14 this]; rfl
  rw [hG, eval_app2 hM' (eval_const _), ev_setp (by bnd) (by bnd)]
  simp [Cmp.eval]

theorem e57 {s : Sh} (h : PreW s) : n57.eval (envI s) = some 0 := by
  have hp := ptrFacts h; have hr := rFacts h
  exact aligned_ne (nA := n54) (nM := n56) rfl rfl (e54 h) (by omega) (by omega) (by omega)

theorem e65 {s : Sh} (h : PreW s) : n65.eval (envI s) = some 0 := by
  have hp := ptrFacts h; have hr := rFacts h
  exact aligned_ne (nA := n63) (nM := n64) rfl rfl (e63 h) (by omega) (by omega) (by omega)

theorem e77 {s : Sh} (h : PreW s) : n77.eval (envI s) = some (s.P + 16 * s.r) := by
  have hp := ptrFacts h; have hr := rFacts h
  have e75 : n75.eval (envI s) = some (s.P + 16 * s.r + 14) :=
    addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
  rw [show n77 = .app2 (.ibin .and ⟨.b, .w64⟩) n75 (.const (2 ^ 64 - 16)) from rfl,
    eval_app2 e75 (eval_const _), ev_and_b (by bnd) (by bnd)]
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (s.P + 16 * s.r).toNat = 16 * y := ⟨(s.P + 16 * s.r).toNat / 16, by omega⟩
  have hyb : y < 2 ^ 60 := by omega
  have h1 : (s.P + 16 * s.r + 14).toNat = 16 * y + 14 := by omega
  have hm : ((2 : ℤ) ^ 64 - 16).toNat = 16 * (2 ^ 60 - 1) := by norm_num
  rw [h1, hm, nat_round16 hyb]
  have h8 : ((16 * y : ℕ) : ℤ) = s.P + 16 * s.r := by rw [← hy, Int.toNat_of_nonneg (by omega)]
  rw [h8]


theorem e93 {s : Sh} (h : PreW s) : n93.eval (envI s) = some (if s.n ≤ 8 * s.r then 1 else 0) := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT; have := h.n0; have := h.n1
  have e92 : n92.eval (envI s) = some (if s.n ≤ 8 * s.r then 1 else 0) := by
    rw [show n92 = .app2 (.setp .ge ⟨.s, .w64⟩) n41 n45 from rfl, eval_app2 (e41 h) (e45 h),
      ev_setp (by bnd) (by bnd)]
    simp [Cmp.eval]
  rw [show n93 = .app2 (.pbin .or) n42 n92 from rfl, eval_app2 (e42 h) e92]
  split_ifs <;> simp [Fn2.eval]

theorem tailGuard {s : Sh} (h : PreW s) {nL nA nGe nG : SymTerm} (j : ℕ) (hj1 : 1 ≤ j) (hj8 : j ≤ 7)
    (hL : nL = .app2 (.setp .lt ⟨.s, .w64⟩) n41 (.const (2 ^ 64 - j)))
    (hA : nA = .app2 (.ibin .add ⟨.s, .w64⟩) n41 (.const j))
    (hGe : nGe = .app2 (.setp .ge ⟨.s, .w64⟩) nA n45)
    (hG : nG = .app2 (.pbin .or) nL nGe) :
    nG.eval (envI s) = some (if s.n ≤ 8 * s.r + j then 1 else 0) := by
  have hT := h.toPreT; have := hT.W2; have hq := qW hT; have := h.n0; have := h.n1
  have eL : nL.eval (envI s) = some 0 := by
    rw [hL, eval_app2 (e41 h) (eval_const _)]
    simp only [Fn2.eval, show (Basic.s = Basic.s) from rfl, ↓reduceIte]
    rw [toSigned_half (by bnd)]
    have : toSigned .w64 (2 ^ 64 - (j : ℤ)) = - j := by
      unfold toSigned; split_ifs with hc
      · simp only [Width.bits]; ring
      · exfalso; simp only [Width.bits] at hc; norm_num at hc; omega
    rw [this]; simp [Cmp.eval]; omega
  have eA : nA.eval (envI s) = some (8 * s.r + j) := addc64 hA (e41 h) (by omega) (by omega) (by omega)
  have eGe : nGe.eval (envI s) = some (if s.n ≤ 8 * s.r + j then 1 else 0) := by
    rw [hGe, eval_app2 eA (e45 h), ev_setp (by bnd) (by bnd)]
    simp [Cmp.eval]
  rw [hG, eval_app2 eL eGe]
  split_ifs <;> simp [Fn2.eval]

theorem e98 {s : Sh} (h : PreW s) : n98.eval (envI s) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) := by
  have := tailGuard h (nG := n98) (nL := n95) (nA := n96) (nGe := n97) 1 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e103 {s : Sh} (h : PreW s) : n103.eval (envI s) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) := by
  have := tailGuard h (nG := n103) (nL := n100) (nA := n101) (nGe := n102) 2 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e108 {s : Sh} (h : PreW s) : n108.eval (envI s) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) := by
  have := tailGuard h (nG := n108) (nL := n105) (nA := n106) (nGe := n107) 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e113 {s : Sh} (h : PreW s) : n113.eval (envI s) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) := by
  have := tailGuard h (nG := n113) (nL := n110) (nA := n111) (nGe := n112) 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e119 {s : Sh} (h : PreW s) : n119.eval (envI s) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) := by
  have := tailGuard h (nG := n119) (nL := n115) (nA := n117) (nGe := n118) 5 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e125 {s : Sh} (h : PreW s) : n125.eval (envI s) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) := by
  have := tailGuard h (nG := n125) (nL := n121) (nA := n123) (nGe := n124) 6 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this
theorem e131 {s : Sh} (h : PreW s) : n131.eval (envI s) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) := by
  have := tailGuard h (nG := n131) (nL := n127) (nA := n129) (nGe := n130) 7 (by norm_num) (by norm_num) rfl rfl rfl rfl
  simpa using this

theorem e79 {s : Sh} (h : PreW s) : N.n79.eval (envI s) = some ((s.P + 16 * s.r) + 4) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e77 h) (by omega) (by norm_num) (by omega)
theorem e80 {s : Sh} (h : PreW s) : N.n80.eval (envI s) = some ((s.P + 16 * s.r) + 8) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e77 h) (by omega) (by norm_num) (by omega)
theorem e82 {s : Sh} (h : PreW s) : N.n82.eval (envI s) = some ((s.P + 16 * s.r) + 12) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e77 h) (by omega) (by norm_num) (by omega)
theorem e83 {s : Sh} (h : PreW s) : N.n83.eval (envI s) = some ((s.A + 16 * s.r) + 4) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e84 {s : Sh} (h : PreW s) : N.n84.eval (envI s) = some ((s.A + 16 * s.r) + 8) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e85 {s : Sh} (h : PreW s) : N.n85.eval (envI s) = some ((s.A + 16 * s.r) + 12) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e133 {s : Sh} (h : PreW s) : N.n133.eval (envI s) = some ((s.A + 16 * s.r) + 2) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e138 {s : Sh} (h : PreW s) : N.n138.eval (envI s) = some ((s.A + 16 * s.r) + 6) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e144 {s : Sh} (h : PreW s) : N.n144.eval (envI s) = some ((s.A + 16 * s.r) + 10) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e54 h) (by omega) (by norm_num) (by omega)
theorem e86 {s : Sh} (h : PreW s) : N.n86.eval (envI s) = some ((s.B + 16 * s.r) + 4) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e87 {s : Sh} (h : PreW s) : N.n87.eval (envI s) = some ((s.B + 16 * s.r) + 8) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e88 {s : Sh} (h : PreW s) : N.n88.eval (envI s) = some ((s.B + 16 * s.r) + 12) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e134 {s : Sh} (h : PreW s) : N.n134.eval (envI s) = some ((s.B + 16 * s.r) + 2) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e139 {s : Sh} (h : PreW s) : N.n139.eval (envI s) = some ((s.B + 16 * s.r) + 6) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e145 {s : Sh} (h : PreW s) : N.n145.eval (envI s) = some ((s.B + 16 * s.r) + 10) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e63 h) (by omega) (by norm_num) (by omega)
theorem e132 {s : Sh} (h : PreW s) : N.n132.eval (envI s) = some ((s.P + 16 * s.r) + 2) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
theorem e136 {s : Sh} (h : PreW s) : N.n136.eval (envI s) = some ((s.P + 16 * s.r) + 4) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
theorem e137 {s : Sh} (h : PreW s) : N.n137.eval (envI s) = some ((s.P + 16 * s.r) + 6) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
theorem e141 {s : Sh} (h : PreW s) : N.n141.eval (envI s) = some ((s.P + 16 * s.r) + 8) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
theorem e143 {s : Sh} (h : PreW s) : N.n143.eval (envI s) = some ((s.P + 16 * s.r) + 10) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)
theorem e147 {s : Sh} (h : PreW s) : N.n147.eval (envI s) = some ((s.P + 16 * s.r) + 12) := by
  have hp := ptrFacts h; have hr := rFacts h
  exact addc64 rfl (e74 h) (by omega) (by norm_num) (by omega)


/-! ## The third input -/

theorem e71 {s : Sh} (h : PreW s) : n71.eval (envI s) = some (s.C + 16 * s.r) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact add64 rfl (e70 h) (e53 h) (by omega) (by omega) (by omega)
theorem e73 {s : Sh} (h : PreW s) : n73.eval (envI s) = some 0 := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact aligned_ne (nA := n71) (nM := n72) rfl rfl (e71 h) (by omega) (by omega) (by omega)
theorem e89 {s : Sh} (h : PreW s) : N.n89.eval (envI s) = some ((s.C + 16 * s.r) + 4) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)
theorem e90 {s : Sh} (h : PreW s) : N.n90.eval (envI s) = some ((s.C + 16 * s.r) + 8) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)
theorem e91 {s : Sh} (h : PreW s) : N.n91.eval (envI s) = some ((s.C + 16 * s.r) + 12) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)
theorem e135 {s : Sh} (h : PreW s) : N.n135.eval (envI s) = some ((s.C + 16 * s.r) + 2) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)
theorem e140 {s : Sh} (h : PreW s) : N.n140.eval (envI s) = some ((s.C + 16 * s.r) + 6) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)
theorem e146 {s : Sh} (h : PreW s) : N.n146.eval (envI s) = some ((s.C + 16 * s.r) + 10) := by
  have hp := ptrFactsC h; have hr := rFacts h
  exact addc64 rfl (e71 h) (by omega) (by norm_num) (by omega)

end Sol.T16
