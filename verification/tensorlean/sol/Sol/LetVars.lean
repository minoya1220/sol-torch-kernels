import Sol.Conc

/-!
# Naming a register's term by a variable

A symbolic run keeps each register's value as a term, and a term that uses a register several
times copies it, so a chain of updates (a running maximum with its index, each step reading the
state three or four times) grows its terms exponentially. `letRep lets` replaces a register's term
`T` by a variable `v` where the list `lets` pairs `T` with `v`; if each thread's valuation gives `v`
the value of `T` (a `Stg.own` step that every lane runs, `Sol.WarpEnv2.stgEnvs_own`), the variable
describes the same register value (`letRep_sound`), so the run stays sound and its terms stay small.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol

/-- The variable `lets` pairs with `t`, or `t` itself. Only a `selp` term is looked up, so the
other registers cost nothing. -/
def letRep (lets : List (SymTerm × Var)) (t : SymTerm) : SymTerm :=
  match t with
  | .app3 .selp _ _ _ =>
    match lets.find? (fun p => symTermEq p.1 t) with
    | some (_, v) => .var v
    | none => t
  | _ => t

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A variable whose value is a term's describes every register value the term describes. -/
theorem readsVal_var_of_eq {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty} {t : SymTerm}
    {v : Var} {x : τ.Holds 𝕜} (hv : envV v = t.evalVal envV M₀) (h : ReadsVal envV M₀ τ t x) :
    ReadsVal envV M₀ τ (.var v) x := by
  have hd : ReadsValDirect envV M₀ τ (.var v) x := by
    have h' := h.direct
    cases τ with
    | pred => intro u hu; exact h' u (by rw [← hu]; simp [SymTerm.evalVal, hv])
    | bits w => intro u hu; exact h' u (by rw [← hu]; simp [SymTerm.evalVal, hv])
  cases τ with
  | pred => exact hd
  | bits w =>
    exact readsValBits_of_app1_eq hd (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)

theorem letRep_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {lets : List (SymTerm × Var)}
    (h : ∀ T v, (T, v) ∈ lets → envV v = T.evalVal envV M₀) : RegMapSound (letRep lets) envV M₀ := by
  intro τ t x hr
  unfold letRep
  split
  · split
    · rename_i T v hf
      have hm := List.mem_of_find?_eq_some hf
      have he := (symTermEq_iff _ _).mp (by simpa using List.find?_some hf)
      exact readsVal_var_of_eq (by rw [h _ _ hm, he]) hr
    · exact hr
  · exact hr

end Sol
