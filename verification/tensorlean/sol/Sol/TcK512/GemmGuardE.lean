import Sol.TcK512.GemmTailE
import Sol.TcK512.GemmRmE
import Sol.Tc.PolyCmp

/-! # The store branches' guards

Each of the epilogue's four store branches tests `col ≥ N ∨ row ≥ M` for the 16-byte block it
stores, as two signed 32-bit comparisons of polynomials in the symbols (checked by the kernel for
every thread). So each guard's value is a comparison of the symbol values (`g_eval`), and the
choice `mvOf a t`, the four answers as bits, makes `decV` sound for thread `t` (`decV_sound`). -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly

/-- A guard's two comparisons, `X ≥ Y` each. -/
def gCmp (t : Nat) (g : SymTerm) : Option ((Poly × Poly) × (Poly × Poly)) :=
  match g with
  | .app2 (.pbin .or) (.app2 (.setp .ge ⟨.s, .w32⟩) X1 Y1) (.app2 (.setp .ge ⟨.s, .w32⟩) X2 Y2) =>
    match cmpOK (CT t) X1 Y1, cmpOK (CT t) X2 Y2 with
    | some c1, some c2 => some (c1, c2)
    | _, _ => none
  | _ => none

def gsOK : Bool := gsE.length == 4 && (List.range 128).all fun t => gsE.all fun g => (gCmp t g).isSome

set_option maxRecDepth 100000 in
theorem gsOK_ok : gsOK = true := by decide +kernel

/-- Whether thread `t` skips the store a guard guards (`true`: past the matrix). -/
def gB (a : Nat → Int) (t : Nat) (g : SymTerm) : Bool :=
  match gCmp t g with
  | some ((p, q), (p', q')) => decide (eval a q ≤ eval a p) || decide (eval a q' ≤ eval a p')
  | none => false

theorem gs_len : gsE.length = 4 := by
  have := gsOK_ok; simp only [gsOK, Bool.and_eq_true, beq_iff_eq] at this; exact this.1

theorem gCmp_some {t : Nat} (ht : t < 128) {g : SymTerm} (hg : g ∈ gsE) : (gCmp t g).isSome = true := by
  have := gsOK_ok
  simp only [gsOK, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2 t (List.mem_range.mpr ht) g hg

theorem g_eval {a : Nat → Int} (ha : InB Bd a) {t : Nat} (ht : t < 128) {g : SymTerm} (hg : g ∈ gsE) :
    g.eval (ceG t a) = some (if gB a t g then 1 else 0) := by
  have hs := gCmp_some ht hg
  obtain ⟨⟨⟨p, q⟩, ⟨p', q'⟩⟩, hc⟩ := Option.isSome_iff_exists.mp hs
  unfold gB; rw [hc]
  unfold gCmp at hc
  split at hc
  · rename_i X1 Y1 X2 Y2
    split at hc
    · rename_i c1 c2 h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have e1 := setp_eval (good_CT t ha) (c := .ge) (t := ⟨.s, .w32⟩) rfl h1
      have e2 := setp_eval (good_CT t ha) (c := .ge) (t := ⟨.s, .w32⟩) rfl h2
      rw [SymTerm.eval, e1, e2]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn2.eval, Cmp.eval]
      by_cases h1 : eval a q ≤ eval a p <;> by_cases h2 : eval a q' ≤ eval a p' <;> simp_all
    · cases hc
  · cases hc

/-- Thread `t`'s choice: bit `j` is whether it skips the `j`-th store. -/
def mvOf (a : Nat → Int) (t : Nat) : Nat :=
  (List.range 4).foldr (fun j acc => (if gB a t (gsE.getD j .unknown) then 2 ^ j else 0) + acc) 0

theorem mvOf_lt (a : Nat → Int) (t : Nat) : mvOf a t < 16 := by
  simp only [mvOf, List.range, List.range.loop, List.foldr]
  split_ifs <;> omega

theorem zip_bv (a : Nat → Int) (t : Nat) : gsE.zip (bv (mvOf a t)) = gsE.map fun g => (g, gB a t g) := by
  have hl := gs_len
  simp only [mvOf, bv]
  rcases h : gsE with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, r⟩⟩⟩⟩⟩ <;> rw [h] at hl <;> simp at hl
  simp only [List.range, List.range.loop, List.foldr, List.getD_cons_zero, List.getD_cons_succ, List.map,
    List.zip_cons_cons, List.zip_nil_right]
  generalize gB a t g0 = b0
  generalize gB a t g1 = b1
  generalize gB a t g2 = b2
  generalize gB a t g3 = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Thread `t`'s choice makes the branch decisions sound. -/
theorem decV_sound {t : Nat} (ht : t < 128) {a : Nat → Int} (ha : InB Bd a) {envV : Var → Option (Val 𝕜)}
    {M₀ : Mem 𝕜} (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decV (mvOf a t) g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decV decL at h
  rcases h0 : decAllE g with _ | x
  · rw [h0, zip_bv] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨g', b'⟩, hf, rfl⟩ := h
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [List.mem_map] at hm
    obtain ⟨g'', hg'', he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hgg : g = g'' := (symTermEq_iff _ _).mp hp
    subst hgg
    exact evalV_of hce (g_eval ha ht hg'')
  · rw [h0] at h
    exact decAllE_sound ht ha hce g b (by rw [h0]; exact h)

end Sol.TcK512.GemmRunE
