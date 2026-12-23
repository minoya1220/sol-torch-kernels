import Reconstruct.WarpBfly2

/-!
# Valuations with warp values, built stage by stage

For a kernel whose lanes run the same code up to a sequence of butterfly shuffles, each thread's
valuation is `gridEnvV` extended, stage by stage, with the shuffle values: at stage `m` (shuffle
site `s`, lane mask `k`, source term `T`), lane `i`'s outgoing value `.warpValue s 1 0` is `T`
evaluated in lane `i`'s valuation so far, and its incoming value `.warpValue s 0 0` is the same for
lane `i ^ k`. `stageEnvs_out` and `stageEnvs_in` give the values back, and `evalVal_congr_P` shows a
term's value is unaffected by later stages, which is what `SymStmt.instr_shfl` and
`CTAAuxSound.ofBflyShfl` ask of the valuation.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.WarpEnv

def fn2EnvFree : Fn2 → Bool
  | .initElem .. | .carried .. | .cutValue .. | .readOf .. => false
  | _ => true

def fn3EnvFree : Fn3 → Bool
  | .wgElemOf .. | .familyReadOf .. | .reduce .. | .substHoles .. => false
  | _ => true

/-- No function in the term reads the valuation by itself. -/
def envFreeT : SymTerm → Bool
  | .const _ | .unknown | .var _ => true
  | .app1 _ a => envFreeT a
  | .app2 f a b => fn2EnvFree f && envFreeT a && envFreeT b
  | .app3 f a b c => fn3EnvFree f && envFreeT a && envFreeT b && envFreeT c

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem fn2_evalVal_congr {e₁ e₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜) {f : Fn2}
    (hf : fn2EnvFree f = true) (u v : Val 𝕜) :
    Fn2.evalVal e₁ M₀ f u v = Fn2.evalVal e₂ M₀ f u v := by
  cases f <;> simp [fn2EnvFree] at hf <;> cases u <;> cases v <;> rfl

theorem evalVal_congr_P {P : Var → Bool} {e₁ e₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    (h : ∀ v, P v = false → e₁ v = e₂ v) :
    ∀ (t : SymTerm), envFreeT t = true → t.mentions P = false → t.evalVal e₁ M₀ = t.evalVal e₂ M₀
  | .const _, _, _ => rfl
  | .unknown, _, _ => rfl
  | .var v, _, hm => h v hm
  | .app1 f a, he, hm => by
    simp only [envFreeT] at he
    simp only [SymTerm.mentions] at hm
    simp only [SymTerm.evalVal, evalVal_congr_P M₀ h a he hm]
  | .app2 f a b, he, hm => by
    simp only [envFreeT, Bool.and_eq_true] at he
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hm
    simp only [SymTerm.evalVal, evalVal_congr_P M₀ h a he.1.2 hm.1, evalVal_congr_P M₀ h b he.2 hm.2]
    cases a.evalVal e₂ M₀ <;> cases b.evalVal e₂ M₀ <;> try rfl
    exact fn2_evalVal_congr M₀ he.1.1 _ _
  | .app3 f a b c, he, hm => by
    simp only [envFreeT, Bool.and_eq_true] at he
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hm
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := he
    have iha := evalVal_congr_P M₀ h a ha hm.1.1
    have ihb := evalVal_congr_P M₀ h b hb hm.1.2
    have ihc := evalVal_congr_P M₀ h c hc hm.2
    cases f <;> try simp [fn3EnvFree] at hf
    all_goals simp only [SymTerm.evalVal, iha, ihb, ihc]

/-- Lane `i`'s partner at lane mask `k` within its warp (itself if that lane is past the CTA). -/
def partner {n : Nat} (k : Nat) (i : Fin n) : Fin n :=
  if h : i.val / 32 * 32 + (i.val % 32 ^^^ k) < n then ⟨_, h⟩ else i

/-- One stage: shuffle `site` with lane mask `k` and source term `T`. -/
def stageStep {n : Nat} (M₀ : Mem 𝕜) (site k : Nat) (T : SymTerm)
    (E : Fin n → Var → Option (Val 𝕜)) : Fin n → Var → Option (Val 𝕜) :=
  fun i v =>
    if v = .warpValue site 1 0 then T.evalVal (E i) M₀
    else if v = .warpValue site 0 0 then T.evalVal (E (partner k i)) M₀
    else E i v

def stageEnvs {n : Nat} (M₀ : Mem 𝕜) : List (Nat × Nat × SymTerm) →
    (Fin n → Var → Option (Val 𝕜)) → Fin n → Var → Option (Val 𝕜)
  | [], E => E
  | (site, k, T) :: rest, E => stageEnvs M₀ rest (stageStep M₀ site k T E)

/-- A warp-value variable of one of the sites `ss`. -/
def isWarpOf (ss : List Nat) : Var → Bool
  | .warpValue s p m => decide (s ∈ ss) && (p == 0 || p == 1) && m == 0
  | _ => false

theorem stageEnvs_other {n : Nat} (M₀ : Mem 𝕜) :
    ∀ (st : List (Nat × Nat × SymTerm)) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) (v : Var),
      isWarpOf (st.map (·.1)) v = false → stageEnvs M₀ st E i v = E i v
  | [], _, _, _, _ => rfl
  | (site, k, T) :: rest, E, i, v, hv => by
    have hv' : isWarpOf (rest.map (·.1)) v = false := by
      cases v <;> simp_all [isWarpOf]
    simp only [stageEnvs]
    rw [stageEnvs_other M₀ rest _ i v hv']
    simp only [stageStep]
    have h1 : v ≠ .warpValue site 1 0 := by intro h; subst h; simp [isWarpOf] at hv
    have h0 : v ≠ .warpValue site 0 0 := by intro h; subst h; simp [isWarpOf] at hv
    simp [h1, h0]

end Sol.WarpEnv

namespace Sol.WarpEnv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem stageEnvs_append {n : Nat} (M₀ : Mem 𝕜) :
    ∀ (pre post : List (Nat × Nat × SymTerm)) (E : Fin n → Var → Option (Val 𝕜)),
      stageEnvs M₀ (pre ++ post) E = stageEnvs M₀ post (stageEnvs M₀ pre E)
  | [], _, _ => rfl
  | (s, k, T) :: rest, post, E => by
    simp only [List.cons_append, stageEnvs]
    exact stageEnvs_append M₀ rest post _

theorem stageEnvs_out {n : Nat} (M₀ : Mem 𝕜) (pre post : List (Nat × Nat × SymTerm))
    (s k : Nat) (T : SymTerm) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n)
    (hpost : s ∉ post.map (·.1)) :
    stageEnvs M₀ (pre ++ (s, k, T) :: post) E i (.warpValue s 1 0) =
      T.evalVal (stageEnvs M₀ pre E i) M₀ := by
  rw [stageEnvs_append]
  simp only [stageEnvs]
  rw [stageEnvs_other M₀ post _ i _ (by simp [isWarpOf, hpost])]
  simp [stageStep]

theorem stageEnvs_in {n : Nat} (M₀ : Mem 𝕜) (pre post : List (Nat × Nat × SymTerm))
    (s k : Nat) (T : SymTerm) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n)
    (hpost : s ∉ post.map (·.1)) :
    stageEnvs M₀ (pre ++ (s, k, T) :: post) E i (.warpValue s 0 0) =
      T.evalVal (stageEnvs M₀ pre E (partner k i)) M₀ := by
  rw [stageEnvs_append]
  simp only [stageEnvs]
  rw [stageEnvs_other M₀ post _ i _ (by simp [isWarpOf, hpost])]
  simp [stageStep]

/-- A stage's source term, evaluated in the final valuation, has the value it had at its stage. -/
theorem stageEnvs_src {n : Nat} (M₀ : Mem 𝕜) (pre post : List (Nat × Nat × SymTerm))
    (s k : Nat) (T : SymTerm) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n)
    (hT : envFreeT T = true) (hm : T.mentions (isWarpOf (s :: post.map (·.1))) = false) :
    T.evalVal (stageEnvs M₀ (pre ++ (s, k, T) :: post) E i) M₀ =
      T.evalVal (stageEnvs M₀ pre E i) M₀ := by
  apply evalVal_congr_P M₀ (P := isWarpOf (s :: post.map (·.1))) _ T hT hm
  intro v hv
  rw [stageEnvs_append]
  simp only [stageEnvs]
  rw [stageEnvs_other M₀ post _ i v (by cases v <;> simp_all [isWarpOf])]
  simp only [stageStep]
  have h1 : v ≠ .warpValue s 1 0 := by intro h; subst h; simp [isWarpOf] at hv
  have h0 : v ≠ .warpValue s 0 0 := by intro h; subst h; simp [isWarpOf] at hv
  simp [h1, h0]

end Sol.WarpEnv
