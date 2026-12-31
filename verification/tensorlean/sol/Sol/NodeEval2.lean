import Sol.NodeEval

/-!
# Rows of arrays with two outer dimensions

Row `q` has the outer indices `q % S` and `q / S`, for first outer size `S`, and starts
`off S s0 s1 q = (q % S) s0 + (q / S) s1` elements into the array.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.IntEval
variable {env : Var → Option ℤ} {q S s0 s1 : ℤ} {o : Nat} {a n0 n1 : SymTerm}

/-- `q / S` and the row offset, for the size at parameter `o` and strides `n0`, `n1`. -/
def outerT (a : SymTerm) (o : Nat) : SymTerm := .app2 (.ibin .div ⟨.s, .w32⟩) a (wT o)
def offT (a : SymTerm) (o : Nat) (n0 n1 : SymTerm) : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) a (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (outerT a o) (wT o))) n0
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (outerT a o) n1)

theorem offT_eval {z : ℤ} (ha : a.eval env = some q) (hS : env (.param o .w32) = some S) (h0 : n0.eval env = some s0)
    (h1 : n1.eval env = some s1) (hq : 0 ≤ q) (hq1 : q < 2 ^ 31) (hS1 : 1 ≤ S) (hS2 : S < 2 ^ 31) (h00 : 0 ≤ s0)
    (h01 : s0 < 2 ^ 31) (h10 : 0 ≤ s1) (h11 : s1 < 2 ^ 31) (hz : q % S * s0 + q / S * s1 = z) (hz1 : z < 2 ^ 31) :
    (offT a o n0 n1).eval env = some z := by
  subst hz
  have hh : ∀ {x : ℤ}, 0 ≤ x → x < 2 ^ 31 → Half .w32 x := fun a b => ⟨a, by simp only [Width.bits]; omega⟩
  obtain ⟨d0, d1, d2, d3, d4, d5, -, d6⟩ := divFacts hq hS1
  have hw := wT_eval hS hS1 hS2
  have m0 := mul_nonneg d3 h00
  have m1 := mul_nonneg d0 h10
  have e1 : (outerT a o).eval env = some (q / S) :=
    (eval_app2 ha hw).trans (ev_div (hh hq hq1) (hh (by omega) hS2) hS1)
  have e2 := (eval_app2 e1 hw).trans (ev_mulLo (t := ⟨.s, .w32⟩) (hh d0 (by omega)) (hh (by omega) hS2) (hh d6 (by omega)))
  have e3 := (eval_app2 ha e2).trans (ev_sub (t := ⟨.s, .w32⟩) (hh hq hq1) (hh d6 (by omega)) (hh (by omega) (by omega)))
  have e4 := (eval_app2 e1 h1).trans (ev_mulLo (t := ⟨.s, .w32⟩) (hh d0 (by omega)) (hh h10 h11) (hh m1 (by omega)))
  show (do Fn3.eval (.madLo ⟨.s, .w32⟩) (← SymTerm.eval env _) (← n0.eval env) (← SymTerm.eval env _)) = _
  rw [e3, h0, e4]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn3.eval, Width.bits]
  rw [show q - q / S * S = q % S by omega, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The largest offset of rows `0` to `M`, and its remainder by 4. -/
theorem off_le {M : ℤ} (hS : 1 ≤ S) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (hq : 0 ≤ q) (hM : q ≤ M) :
    0 ≤ q % S * s0 + q / S * s1 ∧ q % S * s0 + q / S * s1 ≤ (S - 1) * s0 + M / S * s1 := by
  obtain ⟨d0, -, -, d3, d4, -⟩ := divFacts hq hS
  have := mul_le_mul_of_nonneg_right (by omega : q % S ≤ S - 1) h0
  have := mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by omega : 0 < S) hM) h1
  exact ⟨add_nonneg (mul_nonneg d3 h0) (mul_nonneg d0 h1), by omega⟩

/-- What `Facts` asks of an input row: its offset `d` is at most `M`, its `span` bytes don't wrap, and it starts
at a multiple of 16. -/
theorem off_row {x M span d Q : ℤ} (hx : 0 ≤ x) (hS : 1 ≤ S) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h04 : s0 % 4 = 0)
    (h14 : s1 % 4 = 0) (hq : 0 ≤ q) (hM : q ≤ Q) (hd : d = q % S * s0 + q / S * s1) (hM' : M = (S - 1) * s0 + Q / S * s1)
    (hM1 : M < 2 ^ 31) (hend : x + 4 * M + span + 64 < 2 ^ 62) (hx16 : x % 16 = 0) :
    0 ≤ x ∧ 0 ≤ d ∧ d ≤ M ∧ M < 2 ^ 31 ∧ x + 4 * M + span + 64 < 2 ^ 62 ∧ (x + 4 * d) % 16 = 0 := by
  subst hd hM'
  have := off_le hS h0 h1 hq hM
  have := mul_mod_zero (q % S) h04
  have := mul_mod_zero (q / S) h14
  exact ⟨hx, by omega, by omega, hM1, hend, by omega⟩

end Sol.IntEval
