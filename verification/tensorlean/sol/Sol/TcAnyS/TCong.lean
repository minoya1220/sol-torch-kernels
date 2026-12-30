import Sol.TcAnyS.WalkK
import Sol.TcAnyS.DecT

/-! # Runs for different tile counts

The symbolic trace for tile count `T` (`decS T`) steps as the one for 16 tiles wherever every guard it
meets is decided without the tile count or is one of the two K guards deciding alike. `guardsOf n a`
runs `n` steps and lists the K guards met (`true, m` for the loop guard after `m` increments, `false, c`
for the copy-issue test at counter `c`), failing on any other undecided guard. -/

namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- A K guard, by its kind and number. -/
def kGuard (g : SymTerm) : Option (Bool × Nat) :=
  match (List.range 64).find? (fun m => symTermEq g (g45 m)) with
  | some m => some (true, m)
  | none => ((List.range 64).find? (fun c => symTermEq g (g43 c))).map fun c => (false, c)

/-- The guard term a K guard stands for. -/
def kTerm : Bool × Nat → SymTerm
  | (true, m) => g45 m
  | (false, c) => g43 c

theorem kGuard_sound {g : SymTerm} {e : Bool × Nat} (h : kGuard g = some e) : g = kTerm e := by
  unfold kGuard at h
  split at h
  · rename_i m hm
    simp only [Option.some.injEq] at h; subst h
    have := List.find?_some hm
    simpa [symTermEq_eq_beq, kTerm] using this
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have := List.find?_some hc
    simpa [symTermEq_eq_beq, kTerm] using this

/-- The guard a state's next step decides, if its head is a branch. -/
def headGuard (c : CSt) : Option SymTerm :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.ite g _ _) => some (c.regs.guard g)
    | _ => none
  | [] => none

/-- The K guards met in `n` steps from `a` (for 16 tiles), or `none` if another guard needs the count. -/
def guardsOf : Nat → CSt → Option (List (Bool × Nat))
  | 0, _ => some []
  | n + 1, a =>
    let here : Option (List (Bool × Nat)) := match headGuard a with
      | some g => if (decAllG g).isSome then some [] else (kGuard g).map fun e => [e]
      | none => some []
    match here, ctstep Sol.Tc.Gemm.body iex (decS 16) a with
    | some l, some (a', _) => (guardsOf n a').map (l ++ ·)
    | _, _ => none

theorem ctstep_dec_congr {d₁ d₂ : SymTerm → Option Bool} {c : CSt}
    (h : ∀ g, headGuard c = some g → d₁ g = d₂ g) :
    ctstep Sol.Tc.Gemm.body iex d₁ c = ctstep Sol.Tc.Gemm.body iex d₂ c := by
  unfold ctstep
  split
  · rfl
  · rename_i hex
    split
    · rfl
    · rename_i f k hfr
      have hg : ∀ g s₁ s₂, f.dec Sol.Tc.Gemm.body = some (.ite g s₁ s₂) → d₁ (c.regs.guard g) = d₂ (c.regs.guard g) := by
        intro g s₁ s₂ he
        apply h
        simp only [headGuard, hfr, he]
      split
      · rfl
      · rfl
      · rfl
      · rename_i p g s₁ s₂ he
        rw [hg g s₁ s₂ he]
      · rename_i p g s₁ s₂ he
        rw [hg g s₁ s₂ he]
      · rfl
      · rfl
      · rfl

theorem decS_eq_of {T : Nat} {g : SymTerm} (h : (decAllG g).isSome = true ∨ decK T g = decK 16 g) :
    decS T g = decS 16 g := by
  unfold decS
  rcases h with h | h
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    simp only [hb]
  · cases hd : decAllG g with
    | some b => rfl
    | none => exact h

theorem cstepN_decS {T : Nat} : ∀ {n : Nat} {a : CSt} {L : List (Bool × Nat)}, guardsOf n a = some L →
    (∀ e ∈ L, decK T (kTerm e) = decK 16 (kTerm e)) →
    cstepN Sol.Tc.Gemm.body iex (decS T) n a = cstepN Sol.Tc.Gemm.body iex (decS 16) n a
  | 0, a, L, _, _ => rfl
  | n + 1, a, L, hL, hT => by
    simp only [guardsOf] at hL
    have hcong : ctstep Sol.Tc.Gemm.body iex (decS T) a = ctstep Sol.Tc.Gemm.body iex (decS 16) a := by
      apply ctstep_dec_congr
      intro g hg
      rw [hg] at hL
      apply decS_eq_of
      by_cases hs : (decAllG g).isSome = true
      · exact Or.inl hs
      · right
        simp only [hs, Bool.false_eq_true, if_false] at hL
        cases hk : kGuard g with
        | none => simp only [hk, Option.map_none] at hL; cases hL
        | some e =>
          simp only [hk, Option.map_some] at hL
          split at hL
          · rename_i l a' r hl hst
            simp only [Option.some.injEq] at hl
            obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp hL
            rw [kGuard_sound hk]
            exact hT e (by rw [← hl]; simp)
          · cases hL
    simp only [cstepN, hcong]
    split at hL
    · rename_i l a' r hl hst
      rw [hst]
      obtain ⟨L', hL', rfl⟩ := Option.map_eq_some_iff.mp hL
      exact cstepN_decS hL' fun e he => hT e (List.mem_append_right _ he)
    · cases hL


/-- `guardsOf n a`, where `n` steps (for 16 tiles) take `a` to `b`. -/
def guardsTo (n : Nat) (a b : CSt) : Option (List (Bool × Nat)) :=
  match cstepN Sol.Tc.Gemm.body iex (decS 16) n a with
  | some a' => if cstEq a' b then guardsOf n a else none
  | none => none

theorem guardsTo_sound {n : Nat} {a b : CSt} {L : List (Bool × Nat)} (h : guardsTo n a b = some L) :
    guardsOf n a = some L ∧ cstepN Sol.Tc.Gemm.body iex (decS 16) n a = some b := by
  unfold guardsTo at h
  split at h
  · rename_i a' ha'
    split at h
    · rename_i he; exact ⟨h, by rw [ha', cstEq_eq he]⟩
    · cases h
  · cases h

/-- Two stretches: the first from `a` to `b`, then `m` steps from `b`. -/
theorem cstepN_decS_two {T n m : Nat} {a b : CSt} {L₁ L₂ : List (Bool × Nat)}
    (h₁ : guardsTo n a b = some L₁) (h₂ : guardsOf m b = some L₂)
    (hT : ∀ e ∈ L₁ ++ L₂, decK T (kTerm e) = decK 16 (kTerm e)) :
    cstepN Sol.Tc.Gemm.body iex (decS T) (n + m) a = cstepN Sol.Tc.Gemm.body iex (decS 16) (n + m) a := by
  obtain ⟨g₁, s₁⟩ := guardsTo_sound h₁
  rw [cstepN_add, cstepN_add, cstepN_decS g₁ (fun e he => hT e (List.mem_append_left _ he)), s₁]
  simp only [Option.bind_some]
  exact cstepN_decS h₂ (fun e he => hT e (List.mem_append_right _ he))

end Sol.TcAnyS.K
