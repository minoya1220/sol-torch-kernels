import Sol.TcAnyM.LeafT
import Sol.TcAnyM.OutSumT

/-! # A stored sum is a row of A against a row of B over all of K

The four sites of each stored chain share their A and B rows and cover the four k-chunks of a tile
(`cellB`, checked by the kernel). So a chain of products at occurrences below `T` sums, exactly, row
`R` of the CTA's A tile against row `C` of its B tile over all `64 T` columns (`build_rowcol`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.Tc.Poly

/-- A chain's sites: in the loop, recorded at occurrences below 16, one A row and one B row per warp,
the four chunks. -/
def cpCellOK (p : CP) : Bool :=
  p.g.all (fun s => (loopSites TL.mma).contains s) &&
  p.g.all (fun s => (List.range 16).all fun n => (TL.mma.lookup (s, n)).isSome) &&
  (List.range 4).all (fun w => p.g.all fun s => RAs s w == RAs (p.g.headD 0) w &&
    RBs s w + 8 * boS s == RBs (p.g.headD 0) w + 8 * boS (p.g.headD 0)) &&
  ((p.g.map clsOf).insertionSort (· ≤ ·) == [0, 1, 2, 3]) && decide (p.j < 4)

def cellB (stw : List (Nat × SymTerm × SymTerm)) : Bool :=
  stw.all fun e => match readV e.2.2 with
    | some (_, p1, p2) => cpCellOK p1 && cpCellOK p2
    | none => false

theorem cpCell_parts {p : CP} (h : cpCellOK p = true) :
    (∀ s ∈ p.g, s ∈ loopSites TL.mma) ∧ (∀ s ∈ p.g, ∀ n < 16, (TL.mma.lookup (s, n)).isSome = true) ∧
    (∀ w < 4, ∀ s ∈ p.g, RAs s w = RAs (p.g.headD 0) w ∧ RBs s w + 8 * boS s = RBs (p.g.headD 0) w + 8 * boS (p.g.headD 0)) ∧
    (p.g.map clsOf).Perm [0, 1, 2, 3] ∧ p.j < 4 := by
  simp only [cpCellOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, fun w hw s hs => h3 w hw s hs, ?_, by simpa using h5⟩
  rw [← h4]
  exact (List.perm_insertionSort _ _).symm

/-- Every loop site with recorded occurrences below 16 has an entry at every occurrence. -/
theorem mma_some {M s n : Nat} (hs : s ∈ loopSites TL.mma) (hb : ∀ n < 16, (TL.mma.lookup (s, n)).isSome = true)
    (hn : n < M) : ∃ e, (TLx M).mma.lookup (s, n) = some e := by
  have hext : ∀ n, (extE TL.mma mmaSh 16 s n).isSome = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h16 : n < 16
      · rw [extE_lo h16]; exact hb n h16
      · rw [extE_hi (by omega) (by omega)]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ih (n - 3) (by omega))
        rw [hv]; simp [mmaSh]
  by_cases h16 : n < 16
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hb n h16)
    exact ⟨v, lookup_genTab_lo hv⟩
  · have := lookup_genTab_hi (base := TL.mma) (sh := mmaSh) (N := 16) (M := M) (sites := loopSites TL.mma)
      (fun e he => mma_keys e he) hs (by omega) hn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hext n)
    exact ⟨v, by unfold TLx; simp only; rw [this, hv]⟩

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem foldl_add_sumT {f : Nat → 𝕜} : ∀ (l : List Nat) (a : 𝕜),
    l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by simp only [List.foldl_cons, foldl_add_sumT l, List.map_cons, List.sum_cons]; ring

/-- Columns `64 n` to `64 n + 63` by chunk. -/
theorem sum_tile (G : Nat → 𝕜) (n : Nat) :
    ((List.range 4).map fun c => ((List.range 16).map fun kk => G (64 * n + 16 * c + kk)).sum).sum =
      ((List.range 64).map fun q => G (64 * n + q)).sum := by
  rw [show (64 : Nat) = 16 + 16 + 16 + 16 from rfl]
  simp only [List.range_add, List.map_append, List.sum_append, List.map_map]
  simp [Function.comp_def, List.range_succ, add_assoc]

/-- All `64 T` columns by tile. -/
theorem sum_tiles (G : Nat → 𝕜) : ∀ T,
    ((List.range T).map fun n => ((List.range 64).map fun q => G (64 * n + q)).sum).sum =
      ((List.range (64 * T)).map G).sum
  | 0 => by simp
  | T + 1 => by
    rw [List.range_succ (n := T), List.map_append, List.sum_append, sum_tiles G T,
      show 64 * (T + 1) = 64 * T + 64 by ring, List.range_add, List.map_append, List.sum_append, List.map_map]
    simp [Function.comp_def]

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (h9T : 9 ≤ T) (h4 : T ≤ 1000)
include hF hz h9 hok hsok hM h9T h4

/-- **A stored chain's value**, for thread `o` of CTA `c`: row `R` of A's tile against row `C` of
B's over all `64 T` columns, exactly. -/
theorem build_rowcol (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128) {p : CP} (hp : p.ok = true)
    (hc : cpCellOK p = true) :
    ∃ u, (p.build T).evalVal (envP L M₀ c M T o) M₀ = some u ∧
      FP.scalar .f32 u = some ((((List.range (64 * T)).map fun k =>
        AvT M₀ (eval (aOfT L T c) baseAT) T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1) k *
        AvT M₀ (eval (aOfT L T c) baseBT) T
          (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2) k).sum : 𝕜) :
          ExtReal 𝕜) := by
  obtain ⟨hg4, -, hj, -⟩ := CP.ok_parts hp
  obtain ⟨hloop, hbase, hrows, hperm, hj4⟩ := cpCell_parts hc
  let F : Nat → Nat → 𝕜 := fun s k => Sol.Tc.mmaAcc (fragA L M₀ c M T o s k) (fragB L M₀ c M T o s k)
    (fragC L M₀ c M T o s k) (o.val % 32) p.j
  obtain ⟨u, hu, hs⟩ := build_eval (env := envP L M₀ c M T o) (M := M₀) hp T F (by
    intro s _ k _
    have e1 : (6 + 16 * p.j + 256 * k) % 16 = 6 := by omega
    have e2 : (6 + 16 * p.j + 256 * k) / 256 = k := by omega
    have e3 : (6 + 16 * p.j + 256 * k) / 16 % 16 = p.j := by omega
    simp only [envP, e1, e2, e3, if_true, F])
  refine ⟨u, hu, ?_⟩
  rw [hs]
  apply congrArg (fun z : 𝕜 => some (z : ExtReal 𝕜))
  have hM16 : T < M := by unfold Mroom Mmax at hM; omega
  let G : Nat → 𝕜 := fun k =>
    AvT M₀ (eval (aOfT L T c) baseAT) T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1) k *
    AvT M₀ (eval (aOfT L T c) baseBT) T
      (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2) k
  rw [← sum_tiles G T]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hkT : k < T := List.mem_range.mp hk
  rw [← sum_tile G k]
  have hw4 : o.val / 32 < 4 := by omega
  have hF' : ∀ s ∈ p.g, F s k = ((List.range 16).map fun kk => G (64 * k + 16 * clsOf s + kk)).sum := by
    intro s hs
    obtain ⟨e, he⟩ := mma_some (M := M) (n := k) (hloop s hs) (hbase s hs) (by omega)
    obtain ⟨As, Bs, Cs⟩ := e
    simp only [F]
    rw [leaf_eqT hF hz h9 hok hsok hM h9T h4 M₀ c o he hkT hj4, foldl_add_sumT, zero_add]
    obtain ⟨hRA, hRB⟩ := hrows _ hw4 s hs
    apply congrArg List.sum
    apply List.map_congr_left
    intro kk _
    simp only [G]
    rw [hRA, show RBs s (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).2 + 8 * boS s =
      (RBs s (o.val / 32) + 8 * boS s) + (MmaShape.cAt (o.val % 32) p.j).2 by ring, hRB]
  rw [List.map_congr_left hF']
  have hperm' := hperm.map (fun cl => ((List.range 16).map fun kk => G (64 * k + 16 * cl + kk)).sum)
  rw [List.map_map] at hperm'
  rw [show (fun s => ((List.range 16).map fun kk => G (64 * k + 16 * clsOf s + kk)).sum) =
    (fun cl => ((List.range 16).map fun kk => G (64 * k + 16 * cl + kk)).sum) ∘ clsOf from rfl, hperm'.sum_eq]
  simp [List.range_succ]

end Launch

end Sol.TcAnyM.ThreadM
