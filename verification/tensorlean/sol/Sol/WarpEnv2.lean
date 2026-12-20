import Sol.WarpEnv

/-!
# Valuations built from a list of exchange steps

A generalization of `Sol.WarpEnv` for kernels that exchange values through shared memory and lane-0
broadcasts as well as butterfly shuffles. Each step adds one variable to every lane's valuation:
`own v act T` gives lane `i` (where `act i`) the value of `T` in its own valuation so far, and
`pull v src T` gives lane `i` the value of `T` in lane `src i`'s valuation so far. A shuffle is an
`own` of the outgoing value and a `pull` of the incoming one; a shared store is an `own` of its
address and value; a shared load is an `own` of its address and a `pull` of the stored value from the
lane that wrote its cell.
-/

open PtxSem.Semantics PtxSem.Symbolic Sol.WarpEnv

namespace Sol.WarpEnv2

inductive Stg
  | own (v : Var) (act : Nat → Bool) (T : SymTerm)
  | pull (v : Var) (src : Nat → Nat) (T : SymTerm)

def Stg.var : Stg → Var
  | .own v _ _ => v
  | .pull v _ _ => v

def Stg.term : Stg → SymTerm
  | .own _ _ T => T
  | .pull _ _ T => T

/-- Lane `src i`, or `i` itself when that is past the CTA. -/
def srcFin {n : Nat} (src : Nat → Nat) (i : Fin n) : Fin n :=
  if h : src i.val < n then ⟨_, h⟩ else i

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def stgVal {n : Nat} (M₀ : Mem 𝕜) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) : Stg → Option (Val 𝕜)
  | .own _ act T => if act i.val then T.evalVal (E i) M₀ else none
  | .pull _ src T => T.evalVal (E (srcFin src i)) M₀

def stgStep {n : Nat} (M₀ : Mem 𝕜) (s : Stg) (E : Fin n → Var → Option (Val 𝕜)) :
    Fin n → Var → Option (Val 𝕜) :=
  fun i v => if v = s.var then stgVal M₀ E i s else E i v

def stgEnvs {n : Nat} (M₀ : Mem 𝕜) : List Stg → (Fin n → Var → Option (Val 𝕜)) → Fin n → Var → Option (Val 𝕜)
  | [], E => E
  | s :: rest, E => stgEnvs M₀ rest (stgStep M₀ s E)

/-- A variable added by one of the steps. -/
def inVars (vs : List Var) (v : Var) : Bool := decide (v ∈ vs)

theorem stgEnvs_other {n : Nat} (M₀ : Mem 𝕜) :
    ∀ (st : List Stg) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) (v : Var),
      v ∉ st.map Stg.var → stgEnvs M₀ st E i v = E i v
  | [], _, _, _, _ => rfl
  | s :: rest, E, i, v, hv => by
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    simp only [stgEnvs]
    rw [stgEnvs_other M₀ rest _ i v hv.2]
    simp [stgStep, hv.1]

theorem stgEnvs_append {n : Nat} (M₀ : Mem 𝕜) :
    ∀ (pre post : List Stg) (E : Fin n → Var → Option (Val 𝕜)),
      stgEnvs M₀ (pre ++ post) E = stgEnvs M₀ post (stgEnvs M₀ pre E)
  | [], _, _ => rfl
  | s :: rest, post, E => by
    simp only [List.cons_append, stgEnvs]
    exact stgEnvs_append M₀ rest post _

/-- A term that does not mention the variables of the steps from `s` on has the same value in the
final valuations as before `s`. -/
theorem stgEnvs_congr {n : Nat} (M₀ : Mem 𝕜) (pre post : List Stg) (E : Fin n → Var → Option (Val 𝕜))
    (j : Fin n) (T : SymTerm) (hT : envFreeT T = true)
    (hm : T.mentions (inVars (post.map Stg.var)) = false) :
    T.evalVal (stgEnvs M₀ (pre ++ post) E j) M₀ = T.evalVal (stgEnvs M₀ pre E j) M₀ := by
  apply evalVal_congr_P M₀ (P := inVars (post.map Stg.var)) _ T hT hm
  intro v hv
  rw [stgEnvs_append]
  apply stgEnvs_other
  simpa [inVars] using hv

/-- Each step's term reads no environment-dependent function and mentions no variable of itself or
a later step, and no variable is added twice. -/
def stgWF : List Stg → Bool
  | [] => true
  | s :: rest => envFreeT s.term && !(s.term.mentions (inVars ((s :: rest).map Stg.var))) &&
      !((rest.map Stg.var).contains s.var) && stgWF rest

theorem stgWF_split : ∀ (pre : List Stg) {post : List Stg} {s : Stg}, stgWF (pre ++ s :: post) = true →
    envFreeT s.term = true ∧ s.term.mentions (inVars ((s :: post).map Stg.var)) = false ∧
      s.var ∉ post.map Stg.var
  | [], post, s, h => by
    simp only [List.nil_append, stgWF, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1.1, h.1.1.2, ?_⟩
    intro hm; have := h.1.2; simp [hm] at this
  | x :: pre, post, s, h => by
    simp only [List.cons_append, stgWF, Bool.and_eq_true] at h
    exact stgWF_split pre h.2

/-- The value a well-formed list of steps gives a step's variable, in terms of the final valuations. -/
theorem stgEnvs_val {n : Nat} (M₀ : Mem 𝕜) {st : List Stg} (hwf : stgWF st = true) {s : Stg}
    (hmem : s ∈ st) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) :
    stgEnvs M₀ st E i s.var = stgVal M₀ (stgEnvs M₀ st E) i s := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  obtain ⟨hT, hm, hpost⟩ := stgWF_split pre hwf
  rw [stgEnvs_append]
  simp only [stgEnvs]
  rw [stgEnvs_other M₀ post _ i _ hpost]
  simp only [stgStep, if_pos rfl]
  have hc : ∀ j, s.term.evalVal (stgEnvs M₀ (pre ++ s :: post) E j) M₀ =
      s.term.evalVal (stgEnvs M₀ pre E j) M₀ := by
    intro j
    exact stgEnvs_congr M₀ pre (s :: post) E j s.term hT hm
  cases s with
  | own v act T =>
    have h := hc i
    rw [stgEnvs_append] at h; simp only [stgEnvs, Stg.term] at h
    simp only [stgVal, if_true, Stg.var]
    rw [h]
  | pull v src T =>
    have h := hc (srcFin src i)
    rw [stgEnvs_append] at h; simp only [stgEnvs, Stg.term] at h
    simp only [stgVal, if_true, Stg.var]
    rw [h]

theorem stgEnvs_own {n : Nat} (M₀ : Mem 𝕜) {st : List Stg} (hwf : stgWF st = true) {v : Var}
    {act : Nat → Bool} {T : SymTerm} (hmem : Stg.own v act T ∈ st) (E : Fin n → Var → Option (Val 𝕜))
    (i : Fin n) :
    stgEnvs M₀ st E i v = if act i.val then T.evalVal (stgEnvs M₀ st E i) M₀ else none :=
  stgEnvs_val M₀ hwf hmem E i

theorem stgEnvs_pull {n : Nat} (M₀ : Mem 𝕜) {st : List Stg} (hwf : stgWF st = true) {v : Var}
    {src : Nat → Nat} {T : SymTerm} (hmem : Stg.pull v src T ∈ st) (E : Fin n → Var → Option (Val 𝕜))
    (i : Fin n) :
    stgEnvs M₀ st E i v = T.evalVal (stgEnvs M₀ st E (srcFin src i)) M₀ :=
  stgEnvs_val M₀ hwf hmem E i

end Sol.WarpEnv2
