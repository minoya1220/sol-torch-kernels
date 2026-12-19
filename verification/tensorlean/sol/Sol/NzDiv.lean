import Sol.Conc

/-!
# A divisor the forked totality check accepts

The add kernel divides by the parameter `windows` (`div.s32`). With the launch precondition
`1 ≤ windows < 2^31`, the register holding `windows` is rewritten to
`max.s32(and.b32(windows, 2^31 - 1), 1)`, which has the same value and which `divSafe` (our
patch to TensorLean's `isTotalInt`) accepts as a divisor that is never zero.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.StepVal

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def posTerm32 (x : SymTerm) : SymTerm :=
  .app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const (2 ^ 31 - 1))) (.const 1)

/-- Rewrite the 32-bit parameter at offset `off`, read as is, to `posTerm32`. -/
def nzRewrite (off : Nat) : SymTerm → SymTerm
  | .var (.param o .w32) => if o = off then posTerm32 (.var (.param o .w32)) else .var (.param o .w32)
  | t => t

theorem posTerm32_eval (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {x : SymTerm} {z : ℤ}
    (hx : x.evalVal envV M₀ = some (.int z)) (h1 : 1 ≤ z) (h2 : z < 2 ^ 31) :
    (posTerm32 x).evalVal envV M₀ = some (.int z) := by
  have hz0 : 0 ≤ z := by omega
  have hbits : bitsOf .w32 z = z.toNat := by
    simp only [bitsOf, Width.bits]; rw [Int.emod_eq_of_lt hz0 (by omega)]
  have hK : bitsOf .w32 (2 ^ 31 - 1) = 2 ^ 31 - 1 := by decide
  have hand : (z.toNat &&& (2 ^ 31 - 1) : ℕ) = z.toNat := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; apply Nat.mod_eq_of_lt; omega
  simp only [posTerm32, SymTerm.evalVal, hx, Option.bind_eq_bind, Option.bind_some]
  rw [Fn2.evalVal_int (by rfl) (by intro s w h; cases h)]
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some]
  simp only [show ¬ (Basic.b = Basic.s) by decide, ↓reduceIte, hbits, hK, hand, Option.bind_some]
  rw [Fn2.evalVal_int (by rfl) (by intro s w h; cases h)]
  simp only [Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, Option.map_some, Option.some.injEq,
    Val.int.injEq, Width.bits]
  have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
  rw [hzn, Int.emod_eq_of_lt hz0 (by omega)]
  simp only [toSigned, Width.bits]
  have e1 : ¬ ((2 : ℤ) ^ (32 - 1) ≤ z) := by norm_num; omega
  have e2 : ¬ ((2 : ℤ) ^ (32 - 1) ≤ 1) := by norm_num
  simp only [e1, e2, ↓reduceIte]
  rw [max_eq_left h1, Int.emod_eq_of_lt hz0 (by omega)]

theorem readsVal_of_eval_eq {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty} {t t' : SymTerm}
    {v : τ.Holds 𝕜} {z : ℤ} (hr : ReadsVal envV M₀ τ t v) (ht : t.evalVal envV M₀ = some (.int z))
    (ht' : t'.evalVal envV M₀ = some (.int z))
    (hlo32 : SymTerm.mk1 (.lo .b32) t' = .app1 (.lo .b32) t')
    (hhi32 : SymTerm.mk1 (.hi .b32) t' = .app1 (.hi .b32) t')
    (htr : SymTerm.mk1 trunc16Fn t' = .app1 trunc16Fn t')
    (hlo64 : SymTerm.mk1 (.lo .b64) t' = .app1 (.lo .b64) t')
    (hhi64 : SymTerm.mk1 (.hi .b64) t' = .app1 (.hi .b64) t')
    (hlo128 : SymTerm.mk1 (.lo .b128) t' = .app1 (.lo .b128) t')
    (hhi128 : SymTerm.mk1 (.hi .b128) t' = .app1 (.hi .b128) t') :
    ReadsVal envV M₀ τ t' v := by
  have hd := hr.direct
  cases τ with
  | pred =>
    intro u hu; rw [ht', Option.some.injEq] at hu; subst hu; exact hd _ ht
  | bits w =>
    have hd' : ReadsValDirect envV M₀ (.bits w) t' v := by
      intro u hu; rw [ht', Option.some.injEq] at hu; subst hu; exact hd _ ht
    exact readsValBits_of_app1_eq hd' (fun _ => ⟨hlo32, hhi32, htr⟩) (fun _ => ⟨hlo64, hhi64⟩)
      (fun _ => ⟨hlo128, hhi128⟩)

theorem regMapSound_nzRewrite {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {off : Nat} {z : ℤ}
    (hp : envV (.param off .w32) = some (.int z)) (h1 : 1 ≤ z) (h2 : z < 2 ^ 31) :
    RegMapSound (nzRewrite off) envV M₀ := by
  intro τ t v hr
  unfold nzRewrite
  split
  · rename_i o
    split_ifs with ho
    · subst ho
      have ht : (SymTerm.var (.param o .w32)).evalVal envV M₀ = some (.int z) := hp
      exact readsVal_of_eval_eq hr ht (posTerm32_eval envV M₀ ht h1 h2) rfl rfl rfl rfl rfl rfl rfl
    · exact hr
  · exact hr

end Sol
