import Sol.V1Nodes
import Sol.F32Eval

/-! # Values of the vector-width-1 fp32 kernel's integer terms, for symbolic shapes

The thread's row `q` and window `r` are computed by the same terms as in the two-input kernel
(`F32Eval.lean`), so those lemmas carry over (`rfl`). Each element's address is
`base + 4 (q stride + r)`, read off a sign-extended row offset plus the zero-extended window index. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.V1
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT envI qW)
open IntEval

theorem t4 (s : Sh) : N.n4.eval (envI s) = F32.N.n4.eval (envI s) := rfl
theorem t6 (s : Sh) : N.n6.eval (envI s) = F32.N.n6.eval (envI s) := rfl
theorem t14 (s : Sh) : N.n14.eval (envI s) = F32.N.n14.eval (envI s) := rfl
theorem t27 (s : Sh) : N.n27.eval (envI s) = F32.N.n26.eval (envI s) := rfl

theorem e6 {s : Sh} (h : PreT s) : N.n6.eval (envI s) = some (if s.T ≤ s.t then 1 else 0) :=
  (t6 s).trans (F32.e6 h)
theorem e14 {s : Sh} (h : PreT s) : N.n14.eval (envI s) = some s.r := (t14 s).trans (F32.e14 h)
theorem e27 {s : Sh} (h : PreT s) : N.n27.eval (envI s) = some s.q := (t27 s).trans (F32.e26 h)

/-- `cvt.u64.u32` of a nonnegative 32-bit value. -/
theorem ev_cvt_u32_u64 {x : ℤ} (hx : Half .w32 x) :
    Fn1.eval (.cvt false .w32 false .w64 .w64) x = some x := by
  have : Half .w64 x := ⟨hx.1, by have := hx.2; simp only [Width.bits] at *; omega⟩
  simp [Fn1.eval, emod_full hx, emod_full this]

theorem e31 {s : Sh} (h : PreT s) : N.n31.eval (envI s) = some s.r := by
  have := h.W1; have := h.W2; have hq := qW h
  rw [show N.n31 = .app1 (.cvt false .w32 false .w64 .w64) N.n14 from rfl,
    eval_app1 (e14 h) (by simp), ev_cvt_u32_u64 (by bnd)]

/-- The guard of the work path: the thread's element is outside the row. -/
theorem e19 {s : Sh} (h : PreT s) (hn0 : 0 ≤ s.n) (hn1 : s.n < 2 ^ 31) :
    N.n19.eval (envI s) = some (if s.n ≤ s.r then 1 else 0) := by
  have := h.W1; have := h.W2; have hq := qW h
  have e16 : N.n16.eval (envI s) = some 0 := by
    rw [show N.n16 = .app2 (.setp .lt ⟨.s, .w32⟩) N.n14 (.const 0) from rfl,
      eval_app2 (e14 h) (eval_const _), ev_setp (by bnd) (by bnd)]
    simp [Cmp.eval]; omega
  have e18 : N.n18.eval (envI s) = some (if s.n ≤ s.r then 1 else 0) := by
    rw [show N.n18 = .app2 (.setp .ge ⟨.s, .w32⟩) N.n14 (.var (.param 24 .w32)) from rfl,
      eval_app2 (e14 h) (eval_var _), ev_setp (by bnd) (by bnd)]
    simp [Cmp.eval]
  rw [show N.n19 = .app2 (.pbin .or) N.n16 N.n18 from rfl, eval_app2 e16 e18]
  split_ifs <;> simp [Fn2.eval]

/-- An element's address: `base + 4 (q stride + r)`. -/
theorem addr {s : Sh} (h : PreT s) {nS nM nX nY nZ nP : SymTerm} {base stride : ℤ} {sOff pOff : Nat}
    (hS : nS = .var (.param sOff .w32)) (hSv : envI s (.param sOff .w32) = some stride)
    (hM : nM = .app2 (.ibin .mulLo ⟨.s, .w32⟩) N.n27 nS)
    (hX : nX = .app1 (.cvt true .w32 true .w64 .w64) nM)
    (hY : nY = .app2 (.ibin .add ⟨.s, .w64⟩) nX N.n31)
    (hZ : nZ = .app2 (.shl ⟨.b, .w64⟩) nY (.const 2))
    (hP : nP = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param pOff .w64)) nZ)
    (hPv : envI s (.param pOff .w64) = some base)
    (hs0 : 0 ≤ stride) (hs1 : stride < 2 ^ 31) (hq : s.q * stride < 2 ^ 31) (hb0 : 0 ≤ base)
    (hend : base + 4 * (s.q * stride) + 4 * s.W + 64 < 2 ^ 62) :
    nM.eval (envI s) = some (s.q * stride) ∧ nP.eval (envI s) = some (base + 4 * (s.q * stride + s.r)) := by
  have := h.W1; have := h.W2; have hqq := qW h; have := h.t1
  have hqs : 0 ≤ s.q * stride := Int.mul_nonneg hqq.1 hs0
  have hSe : nS.eval (envI s) = some stride := by rw [hS]; exact hSv
  have hMe : nM.eval (envI s) = some (s.q * stride) := by
    rw [hM, eval_app2 (e27 h) hSe, ev_mulLo (by bnd) (by bnd) (by bnd)]
  have hXe : nX.eval (envI s) = some (s.q * stride) := by
    rw [hX, eval_app1 hMe (by simp), ev_cvt_s32_s64 (by bnd)]
  have hYe : nY.eval (envI s) = some (s.q * stride + s.r) := by
    rw [hY, eval_app2 hXe (e31 h), ev_add (by bnd) (by bnd) (by bnd)]
  have hZe : nZ.eval (envI s) = some ((s.q * stride + s.r) * 2 ^ 2) := by
    rw [hZ, show (SymTerm.const 2) = SymTerm.const ((2 : ℕ) : ℤ) from rfl,
      eval_app2 hYe (eval_const _), ev_shl 2 (by decide) (by bnd)]
  refine ⟨hMe, ?_⟩
  rw [hP, eval_app2 (by rw [eval_var]; exact hPv) hZe, ev_add (by bnd) (by bnd) (by bnd)]
  congr 1; ring


/-- What a thread with an element needs: bounds on its row offsets and the pointers. -/
structure PreW (s : Sh) : Prop extends PreT s where
  tT : s.t < s.T
  n0 : 0 ≤ s.n
  n1 : s.n < 2 ^ 31
  sa0 : 0 ≤ s.sa
  sb0 : 0 ≤ s.sb
  so0 : 0 ≤ s.so
  sa1 : s.sa < 2 ^ 31
  sb1 : s.sb < 2 ^ 31
  so1 : s.so < 2 ^ 31
  a0 : 0 ≤ s.a
  b0 : 0 ≤ s.b
  o0 : 0 ≤ s.o
  qa : s.q * s.sa < 2 ^ 31
  qb : s.q * s.sb < 2 ^ 31
  qo : s.q * s.so < 2 ^ 31
  aEnd : s.a + 4 * (s.q * s.sa) + 4 * s.W + 64 < 2 ^ 62
  bEnd : s.b + 4 * (s.q * s.sb) + 4 * s.W + 64 < 2 ^ 62
  oEnd : s.o + 4 * (s.q * s.so) + 4 * s.W + 64 < 2 ^ 62

theorem e35 {s : Sh} (h : PreW s) : N.n35.eval (envI s) = some (s.P + 4 * s.r) := by
  rw [(addr h.toPreT (nS := N.n28) (nM := N.n29) (nX := N.n30) (nY := N.n32) (nZ := N.n34) (nP := N.n35)
    (sOff := 48) (pOff := 16) rfl rfl rfl rfl rfl rfl rfl rfl h.so0 h.so1 h.qo h.o0 h.oEnd).2]
  unfold Sol.F32.Sh.P; congr 1; ring
theorem e42 {s : Sh} (h : PreW s) : N.n42.eval (envI s) = some (s.A + 4 * s.r) := by
  rw [(addr h.toPreT (nS := N.n37) (nM := N.n38) (nX := N.n39) (nY := N.n40) (nZ := N.n41) (nP := N.n42)
    (sOff := 40) (pOff := 0) rfl rfl rfl rfl rfl rfl rfl rfl h.sa0 h.sa1 h.qa h.a0 h.aEnd).2]
  unfold Sol.F32.Sh.A; congr 1; ring
theorem e49 {s : Sh} (h : PreW s) : N.n49.eval (envI s) = some (s.B + 4 * s.r) := by
  rw [(addr h.toPreT (nS := N.n44) (nM := N.n45) (nX := N.n46) (nY := N.n47) (nZ := N.n48) (nP := N.n49)
    (sOff := 44) (pOff := 8) rfl rfl rfl rfl rfl rfl rfl rfl h.sb0 h.sb1 h.qb h.b0 h.bEnd).2]
  unfold Sol.F32.Sh.B; congr 1; ring

end Sol.V1
