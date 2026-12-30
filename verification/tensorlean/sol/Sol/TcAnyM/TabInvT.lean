import Sol.TcAnyM.KeyM
import Sol.WarpEnv

/-! # What every entry of the extended tables keeps

A property the recorded entries have and the trip shift keeps holds of every entry the extended
tables give (`genTab_inv`). For the renaming: mentions and the environment-free shape (`mentions_rn`,
`envFreeT_rn`), and a term with no warp value is left alone (`rn_noWarp`). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic

variable {α : Type}

theorem extE_inv {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N s : Nat} {P : α → Prop}
    (hb : ∀ e ∈ base, P e.2) (hs : ∀ v v', P v → sh v = some v' → P v') :
    ∀ n v, extE base sh N s n = some v → P v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v h
    rw [extE] at h
    split at h
    · exact hb _ (Sol.TcAnyS.lookup_mem' h)
    · split at h
      · cases h
      · cases hx : extE base sh N s (n - 3) with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx] at h
          exact hs w v (ih (n - 3) (by omega) w hx) h

theorem genTab_inv {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    {P : α → Prop} (hb : ∀ e ∈ base, P e.2) (hs : ∀ v v', P v → sh v = some v' → P v')
    {k : Nat × Nat} {v : α} (h : (genTab base sh N sites M).lookup k = some v) : P v := by
  have hm := Sol.TcAnyS.lookup_mem' h
  unfold genTab at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hb _ hm
  · simp only [List.mem_flatMap, List.mem_range'] at hm
    obtain ⟨b, -, hb'⟩ := hm
    simp only [genRow, List.mem_filterMap, Option.map_eq_some_iff] at hb'
    obtain ⟨s', -, w, hw, he⟩ := hb'
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact extE_inv hb hs b w hw

theorem mentions_rn (ρ : Var → Var) (P : Var → Bool) (t : SymTerm) :
    (rn ρ t).mentions P = t.mentions (fun v => P (ρ v)) := by
  induction t with
  | const z => rfl
  | unknown => rfl
  | var v => rfl
  | app1 f a ih => simp only [rn, SymTerm.mentions, ih]
  | app2 f a b iha ihb => simp only [rn, SymTerm.mentions, iha, ihb]
  | app3 f a b c iha ihb ihc => simp only [rn, SymTerm.mentions, iha, ihb, ihc]

theorem mentions_congr {P Q : Var → Bool} (h : ∀ v, P v = Q v) (t : SymTerm) : t.mentions P = t.mentions Q := by
  have : P = Q := funext h
  rw [this]

theorem envFreeT_rn (ρ : Var → Var) (t : SymTerm) : Sol.WarpEnv.envFreeT (rn ρ t) = Sol.WarpEnv.envFreeT t := by
  induction t with
  | const z => rfl
  | unknown => rfl
  | var v => rfl
  | app1 f a ih => simp only [rn, Sol.WarpEnv.envFreeT, ih]
  | app2 f a b iha ihb => simp only [rn, Sol.WarpEnv.envFreeT, iha, ihb]
  | app3 f a b c iha ihb ihc => simp only [rn, Sol.WarpEnv.envFreeT, iha, ihb, ihc]

/-- A warp value. -/
def isWarpV : Var → Bool
  | .warpValue .. => true
  | _ => false

theorem rn_noWarp {ρ : Var → Var} (hρ : ∀ v, isWarpV v = false → ρ v = v) {t : SymTerm}
    (h : t.mentions isWarpV = false) : rn ρ t = t := by
  induction t with
  | const z => rfl
  | unknown => rfl
  | var v => simp only [SymTerm.mentions] at h; simp only [rn, hρ v h]
  | app1 f a ih => simp only [SymTerm.mentions] at h; simp only [rn, ih h]
  | app2 f a b iha ihb =>
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at h; simp only [rn, iha h.1, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at h; simp only [rn, iha h.1.1, ihb h.1.2, ihc h.2]

theorem ρL_noWarp (d : Nat) : ∀ v, isWarpV v = false → ρL d v = v := by
  intro v hv; cases v <;> simp_all [isWarpV, ρL]

end Sol.TcAnyM
