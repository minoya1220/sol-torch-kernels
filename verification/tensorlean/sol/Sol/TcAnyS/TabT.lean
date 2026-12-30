import Sol.TcAnyS.K512Tab

/-! # Tables for any number of trips

The recorded tables stop at occurrence 15 (16 trips). `genTab base sh N sites M` extends a table past
occurrence `N` up to `M`: the entry at occurrence `n ≥ N` is the one three occurrences earlier, shifted
by `sh` (the three-trip shift the recorded tables are checked to follow). The recorded entries come
first, so a lookup the recorded table answers is answered alike. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

variable {α : Type}

/-- The entry at site `s`, occurrence `n`: recorded below `N`, else the one three before, shifted. -/
def extE (base : List ((Nat × Nat) × α)) (sh : α → Option α) (N s : Nat) (n : Nat) : Option α :=
  if n < N then base.lookup (s, n)
  else if n < 3 then none
  else (extE base sh N s (n - 3)).bind sh
termination_by n
decreasing_by omega

theorem extE_lo {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N s n : Nat} (h : n < N) :
    extE base sh N s n = base.lookup (s, n) := by
  rw [extE]; simp [h]

theorem extE_hi {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N s n : Nat} (h3 : 3 ≤ N) (h : N ≤ n) :
    extE base sh N s n = (extE base sh N s (n - 3)).bind sh := by
  rw [extE]; simp [show ¬n < N by omega, show ¬n < 3 by omega]

/-- The entries of occurrence `n`, one per listed site that has one. -/
def genRow (base : List ((Nat × Nat) × α)) (sh : α → Option α) (N : Nat) (sites : List Nat) (n : Nat) :
    List ((Nat × Nat) × α) :=
  sites.filterMap fun s => (extE base sh N s n).map fun v => ((s, n), v)

/-- The recorded table, then occurrences `N` to `M - 1` generated. -/
def genTab (base : List ((Nat × Nat) × α)) (sh : α → Option α) (N : Nat) (sites : List Nat) (M : Nat) :
    List ((Nat × Nat) × α) :=
  base ++ (List.range' N (M - N)).flatMap (genRow base sh N sites)

theorem lookup_append_some {l₁ l₂ : List ((Nat × Nat) × α)} {k : Nat × Nat} {v : α}
    (h : l₁.lookup k = some v) : (l₁ ++ l₂).lookup k = some v := by
  induction l₁ with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hk : k == e.1
    · rw [hk] at h; exact ih h
    · rw [hk] at h; exact h

theorem lookup_append_none {l₁ l₂ : List ((Nat × Nat) × α)} {k : Nat × Nat}
    (h : l₁.lookup k = none) : (l₁ ++ l₂).lookup k = l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons e l ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hk : k == e.1
    · rw [hk] at h; exact ih h
    · rw [hk] at h; cases h

theorem lookup_none_of_keys {l : List ((Nat × Nat) × α)} {k : Nat × Nat} (h : ∀ e ∈ l, e.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.lookup]
    have he := h e (by simp)
    have : (k == e.1) = false := by simp only [beq_eq_false_iff_ne]; exact fun h' => he h'.symm
    simp only [this]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem genRow_keys {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N : Nat} {sites : List Nat} {n : Nat} :
    ∀ e ∈ genRow base sh N sites n, e.1.2 = n := by
  intro e he
  simp only [genRow, List.mem_filterMap, Option.map_eq_some_iff] at he
  obtain ⟨s, -, v, -, rfl⟩ := he
  rfl

theorem lookup_genRow {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N : Nat} {n s : Nat} :
    ∀ {sites : List Nat}, s ∈ sites → (genRow base sh N sites n).lookup (s, n) = extE base sh N s n
  | [], h => by simp at h
  | s' :: sites, h => by
    simp only [genRow, List.filterMap_cons]
    by_cases hs : s' = s
    · subst hs
      cases he : extE base sh N s' n with
      | none =>
        simp only [Option.map_none]
        by_cases hm : s' ∈ sites
        · exact lookup_genRow hm |>.trans he
        · apply lookup_none_of_keys
          intro e hmem
          simp only [List.mem_filterMap, Option.map_eq_some_iff] at hmem
          obtain ⟨s'', hs'', v, -, rfl⟩ := hmem
          intro heq
          simp only [Prod.mk.injEq] at heq
          exact hm (heq.1 ▸ hs'')
      | some v => simp [List.lookup]
    · have hm : s ∈ sites := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hs
        · exact h
      have ih := lookup_genRow (base := base) (sh := sh) (N := N) (n := n) hm
      cases he : extE base sh N s' n with
      | none => simpa [genRow] using ih
      | some v =>
        simp only [Option.map_some, List.lookup]
        have : ((s, n) == (s', n)) = false := by simp [Ne.symm hs]
        simp only [this]
        simpa [genRow] using ih

theorem lookup_flatMap_rows {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N : Nat} {sites : List Nat}
    {s n : Nat} (hs : s ∈ sites) : ∀ (a c : Nat), a ≤ n → n < a + c →
    ((List.range' a c).flatMap (genRow base sh N sites)).lookup (s, n) = extE base sh N s n
  | a, 0, h1, h2 => by omega
  | a, c + 1, h1, h2 => by
    rw [List.range'_succ, List.flatMap_cons]
    by_cases ha : a = n
    · subst ha
      cases hr : (genRow base sh N sites a).lookup (s, a) with
      | none =>
        rw [lookup_append_none hr]
        rw [lookup_genRow hs] at hr
        rw [hr]
        apply lookup_none_of_keys
        intro e he
        simp only [List.mem_flatMap, List.mem_range'] at he
        obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := he
        have := genRow_keys e hb
        intro heq; rw [heq] at this; simp at this; omega
      | some v => rw [lookup_append_some hr, ← hr, lookup_genRow hs]
    · have hr : (genRow base sh N sites a).lookup (s, n) = none := by
        apply lookup_none_of_keys
        intro e he heq
        have := genRow_keys e he
        rw [heq] at this
        exact ha this.symm
      rw [lookup_append_none hr]
      exact lookup_flatMap_rows hs (a + 1) c (by omega) (by omega)

/-- Below `N`, the generated table answers as the recorded one. -/
theorem lookup_genTab_lo {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    {k : Nat × Nat} {v : α} (h : base.lookup k = some v) : (genTab base sh N sites M).lookup k = some v :=
  lookup_append_some h

/-- From `N` on, a listed site's entry is the generated one. -/
theorem lookup_genTab_hi {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    (hb : ∀ e ∈ base, e.1.2 < N) {s n : Nat} (hs : s ∈ sites) (h1 : N ≤ n) (h2 : n < M) :
    (genTab base sh N sites M).lookup (s, n) = extE base sh N s n := by
  unfold genTab
  rw [lookup_append_none (lookup_none_of_keys fun e he heq => by
    have := hb e he; rw [heq] at this; simp at this; omega)]
  exact lookup_flatMap_rows hs N (M - N) h1 (by omega)


theorem lookup_genTab_lo' {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    {s n : Nat} (h : n < N) : (genTab base sh N sites M).lookup (s, n) = base.lookup (s, n) := by
  unfold genTab
  cases hb : base.lookup (s, n) with
  | some v => exact lookup_append_some hb
  | none =>
    rw [lookup_append_none hb]
    apply lookup_none_of_keys
    intro e he heq
    simp only [List.mem_flatMap, List.mem_range'] at he
    obtain ⟨b, ⟨i, hi, rfl⟩, hb'⟩ := he
    have := genRow_keys e hb'
    rw [heq] at this; simp at this; omega

theorem lookup_mem' {l : List ((Nat × Nat) × α)} {k : Nat × Nat} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.lookup] at h
    cases hk : k == e.1
    · rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hk] at h; simp only [Option.some.injEq] at h
      have := beq_iff_eq.mp hk; subst this; subst h; simp

theorem site_of_genTab {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    (hb : ∀ e ∈ base, e.1.2 < N) {s n : Nat} {v : α} (hn : N ≤ n)
    (h : (genTab base sh N sites M).lookup (s, n) = some v) : s ∈ sites := by
  unfold genTab at h
  rw [lookup_append_none (lookup_none_of_keys fun e he heq => by
    have := hb e he; rw [heq] at this; simp at this; omega)] at h
  have hm := lookup_mem' h
  simp only [List.mem_flatMap, List.mem_range'] at hm
  obtain ⟨b, -, hb'⟩ := hm
  simp only [genRow, List.mem_filterMap, Option.map_eq_some_iff] at hb'
  obtain ⟨s', hs', w, -, he⟩ := hb'
  simp only [Prod.mk.injEq] at he
  rw [← he.1.1]; exact hs'

/-- The generated table repeats every three occurrences from occurrence 1, as the recorded one does
below `N`. -/
theorem genTab_per {base : List ((Nat × Nat) × α)} {sh : α → Option α} {N M : Nat} {sites : List Nat}
    (h3 : 3 ≤ N) (hb : ∀ e ∈ base, e.1.2 < N)
    (hsites : ∀ s n v, base.lookup (s, n) = some v → 1 ≤ n → s ∈ sites)
    (hper : ∀ s n v, 1 ≤ n → n + 3 < N → base.lookup (s, n) = some v → base.lookup (s, n + 3) = sh v)
    {s n : Nat} {v : α} (h1 : 1 ≤ n) (h2 : n + 3 < M) (hv : (genTab base sh N sites M).lookup (s, n) = some v) :
    (genTab base sh N sites M).lookup (s, n + 3) = sh v := by
  by_cases hA : n + 3 < N
  · rw [lookup_genTab_lo' hA]
    rw [lookup_genTab_lo' (by omega)] at hv
    exact hper s n v h1 hA hv
  · have hE : extE base sh N s n = some v := by
      by_cases hn : n < N
      · rw [extE_lo hn]; rwa [lookup_genTab_lo' hn] at hv
      · have hs := site_of_genTab hb (by omega) hv
        rwa [lookup_genTab_hi hb hs (by omega) (by omega)] at hv
    have hs : s ∈ sites := by
      by_cases hn : n < N
      · rw [lookup_genTab_lo' hn] at hv; exact hsites s n v hv h1
      · exact site_of_genTab hb (by omega) hv
    rw [lookup_genTab_hi hb hs (by omega) h2, extE_hi h3 (by omega), show n + 3 - 3 = n by omega, hE]
    rfl

end Sol.TcAnyS
