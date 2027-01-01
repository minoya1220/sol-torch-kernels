import Sol.TcAnyM.OutValT
import Sol.Tc.MmaErr

/-! # A stored chain on the hardware, for `K = 64 T`

Each `mma` product of the `T`-tile run, taken as the tensor core computes it (`MmaBf16`), is within
`rhoM` of its 16 products' magnitudes and `tauM` of their exact sum (`leaf_hwT`). A stored chain adds
`4 T` of them in f32, to nearest; so it is within `EchT` of the exact row-times-row sum over all
`64 T` columns (`chain_hwT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.GridBridge
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.Tc.Poly
open Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.Tc.MmaErr (u32 e32 rhoM tauM padM MmaBf16 mma_leaf mma_err tree_hw u32_nonneg e32_nonneg rhoM_le tauM_le maxF32_ge e32_le u32_eq)
open Sol.Tc.GemmErrG (addTreeH nodes height)
open Sol.Tc.GemmOutG (leaves)

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section Ops
variable (U : Unspecified 𝕜) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T : Nat)

/-- An `mma` output element's products, as the tensor core takes them. -/
def mmaPrT (i : Fin 128) (s n j : Nat) : List (𝕜 × 𝕜) :=
  (List.range 16).map fun k =>
    (fragA L M₀ c M T i s n (Sol.Tc.laneA (MmaShape.cAt (i.val % 32) j).1 k) (Sol.Tc.idxA (MmaShape.cAt (i.val % 32) j).1 k),
     fragB L M₀ c M T i s n (Sol.Tc.laneB k (MmaShape.cAt (i.val % 32) j).2) (Sol.Tc.idxB k (MmaShape.cAt (i.val % 32) j).2))

/-- The main loop's valuation on the hardware: each `mma` product, the tensor core's accumulation of
its products and the zero accumulator, fit to f32; everything else as the semantics has it. -/
def envPH (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 6 then
      (FP.fit .f32 {} ((U.mma .bf16 0 (mmaPrT L M₀ c M T i s (p / 256) (p / 16 % 16)) : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
    else E1 L M₀ c M T i v
  | _ => E1 L M₀ c M T i v

/-- The real value an f32 item takes. -/
def hwR (i : Fin 128) (v : Var) : 𝕜 := realOf ((envPH U L M₀ c M T i v).bind (FP.ofVal .fp32))

end Ops

/-! ## Sums over a chain -/

theorem chainOf_tree {md : FMods} (hmd : md = {}) : ∀ (L : List SymTerm), (∀ t ∈ L, addTreeH t = true ∧ nodes t = 0 ∧ height t = 0) →
    addTreeH (chainOf (.fbin .add md .f32) L (.const 0)) = true ∧
      nodes (chainOf (.fbin .add md .f32) L (.const 0)) = L.length ∧
      height (chainOf (.fbin .add md .f32) L (.const 0)) ≤ L.length
  | [], _ => by simp [chainOf, addTreeH, nodes, height]
  | t :: L, h => by
    obtain ⟨a, n, hh⟩ := h t (by simp)
    obtain ⟨a', n', h'⟩ := chainOf_tree hmd L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    subst hmd
    simp only [chainOf, addTreeH, beq_self_eq_true, a, a', Bool.and_self, nodes, n, n', height, hh,
      List.length_cons, true_and]
    omega

theorem chainOfR_tree {md : FMods} (hmd : md = {}) : ∀ (L : List SymTerm), (∀ t ∈ L, addTreeH t = true ∧ nodes t = 0 ∧ height t = 0) →
    addTreeH (chainOfR (.fbin .add md .f32) L (.const 0)) = true ∧
      nodes (chainOfR (.fbin .add md .f32) L (.const 0)) = L.length ∧
      height (chainOfR (.fbin .add md .f32) L (.const 0)) ≤ L.length
  | [], _ => by simp [chainOfR, addTreeH, nodes, height]
  | t :: L, h => by
    obtain ⟨a, n, hh⟩ := h t (by simp)
    obtain ⟨a', n', h'⟩ := chainOfR_tree hmd L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    subst hmd
    simp only [chainOfR, addTreeH, beq_self_eq_true, a, a', Bool.and_self, nodes, n, n', height, hh,
      List.length_cons, true_and]
    omega

theorem chainOf_leaves (f : Fn2) (φ : Var → 𝕜) : ∀ L : List SymTerm,
    ((leaves (chainOf f L (.const 0))).map φ).sum = (L.map fun t => ((leaves t).map φ).sum).sum
  | [] => by simp [chainOf, leaves]
  | t :: L => by
    simp only [chainOf, leaves, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [chainOf_leaves f φ L]

theorem chainOfR_leaves (f : Fn2) (φ : Var → 𝕜) : ∀ L : List SymTerm,
    ((leaves (chainOfR f L (.const 0))).map φ).sum = (L.map fun t => ((leaves t).map φ).sum).sum
  | [] => by simp [chainOfR, leaves]
  | t :: L => by
    simp only [chainOfR, leaves, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [chainOfR_leaves f φ L]; ring

theorem canon_sum (g : List Nat) (j : Nat) (φ : Var → 𝕜) : ∀ n,
    ((canon g j n).map fun t => ((leaves t).map φ).sum).sum =
      ((List.range n).map fun k => (g.map fun s => φ (.warpValue s (6 + 16 * j + 256 * k) 0)).sum).sum
  | 0 => by simp [canon]
  | n + 1 => by
    rw [canon, List.map_append, List.sum_append, canon_sum g j φ n, List.range_succ, List.map_append,
      List.sum_append]
    simp only [grp, List.map_map, Function.comp_def, pvT, leaves, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_singleton, List.sum_singleton]
    ring

theorem build_tree {p : CP} (hp : p.ok = true) (hrn : p.f = .fbin .add {} .f32) (n : Nat) :
    addTreeH (p.build n) = true ∧ nodes (p.build n) = 4 * n ∧ height (p.build n) ≤ 4 * n := by
  obtain ⟨hg4, hg, hj, -⟩ := CP.ok_parts hp
  have hL : ∀ t ∈ canon p.g p.j n, addTreeH t = true ∧ nodes t = 0 ∧ height t = 0 := by
    intro t ht
    obtain ⟨s, -, k, -, rfl⟩ := mem_canon ht
    refine ⟨?_, rfl, rfl⟩
    simp only [pvT, addTreeH, beq_iff_eq]; omega
  have hlen := canon_len hg4 p.j n
  unfold CP.build chainB
  rw [hrn]
  split
  · obtain ⟨a, b, c⟩ := chainOfR_tree rfl _ hL; exact ⟨a, by rw [b, hlen], by rw [hlen] at c; exact c⟩
  · obtain ⟨a, b, c⟩ := chainOf_tree rfl _ hL; exact ⟨a, by rw [b, hlen], by rw [hlen] at c; exact c⟩

theorem build_leaves (p : CP) (φ : Var → 𝕜) (n : Nat) :
    ((leaves (p.build n)).map φ).sum =
      ((List.range n).map fun k => (p.g.map fun s => φ (.warpValue s (6 + 16 * p.j + 256 * k) 0)).sum).sum := by
  unfold CP.build chainB
  split
  · rw [chainOfR_leaves, canon_sum]
  · rw [chainOf_leaves, canon_sum]

theorem mem_build_leaves {p : CP} {n : Nat} {v : Var} (hv : v ∈ leaves (p.build n)) :
    ∃ s ∈ p.g, ∃ k < n, v = .warpValue s (6 + 16 * p.j + 256 * k) 0 := by
  have key : ∀ (f : Fn2) (L : List SymTerm), (∀ t ∈ L, ∃ s ∈ p.g, ∃ k < n, t = pvT s p.j k) →
      (v ∈ leaves (chainOf f L (.const 0)) ∨ v ∈ leaves (chainOfR f L (.const 0))) →
      ∃ s ∈ p.g, ∃ k < n, v = .warpValue s (6 + 16 * p.j + 256 * k) 0 := by
    intro f L
    induction L with
    | nil => intro _ h; simp [chainOf, chainOfR, leaves] at h
    | cons t L ih =>
      intro hL h
      obtain ⟨s, hs, k, hk, rfl⟩ := hL t (by simp)
      simp only [chainOf, chainOfR, leaves, List.mem_append, pvT, List.mem_singleton] at h
      rcases h with (h | h) | (h | h)
      · exact ⟨s, hs, k, hk, h⟩
      · exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (Or.inl h)
      · exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (Or.inr h)
      · exact ⟨s, hs, k, hk, h⟩
  have hL : ∀ t ∈ canon p.g p.j n, ∃ s ∈ p.g, ∃ k < n, t = pvT s p.j k := fun t ht => mem_canon ht
  unfold CP.build chainB at hv
  split at hv
  · exact key p.f _ hL (Or.inr hv)
  · exact key p.f _ hL (Or.inl hv)

/-- Four k-chunks of 16 make each tile of 64, in any order of the sites. -/
theorem regroup (G : Nat → 𝕜) {g : List Nat} (hperm : (g.map clsOf).Perm [0, 1, 2, 3]) (n : Nat) :
    ((List.range n).map fun k => (g.map fun s => ((List.range 16).map fun kk => G (64 * k + 16 * clsOf s + kk)).sum).sum).sum =
      ((List.range (64 * n)).map G).sum := by
  rw [← sum_tiles G n]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [← sum_tile G k]
  have hperm' := hperm.map (fun cl => ((List.range 16).map fun kk => G (64 * k + 16 * cl + kk)).sum)
  rw [List.map_map] at hperm'
  rw [show (fun s => ((List.range 16).map fun kk => G (64 * k + 16 * clsOf s + kk)).sum) =
    (fun cl => ((List.range 16).map fun kk => G (64 * k + 16 * cl + kk)).sum) ∘ clsOf from rfl, hperm'.sum_eq]
  simp [List.range_succ]

theorem cls_lt {g : List Nat} (hperm : (g.map clsOf).Perm [0, 1, 2, 3]) {s : Nat} (hs : s ∈ g) : clsOf s < 4 := by
  have : clsOf s ∈ [0, 1, 2, 3] := hperm.mem_iff.mp (List.mem_map_of_mem hs)
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at this
  omega

/-! ## One `mma` element -/

/-- An `mma` element on the hardware, with a zero accumulator and elements at most `amax ≤ 2^40`. -/
theorem mma_leaf2T (U : Unspecified 𝕜) (htc : MmaBf16 U) (Pr : List (𝕜 × 𝕜)) (hlen : Pr.length = 16)
    (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ)) (hA : ∀ p ∈ Pr, |p.1| ≤ amax) (hB : ∀ p ∈ Pr, |p.2| ≤ amax)
    (hS : (Pr.map fun p => |p.1 * p.2|).sum ≤ 2 ^ (100 : ℕ)) :
    ∃ r : 𝕜, FP.fit .f32 {} ((U.mma .bf16 0 Pr : 𝕜) : ExtReal 𝕜) = some (r : ExtReal 𝕜) ∧
      |r - (Pr.map fun p => p.1 * p.2).sum| ≤ rhoM * (Pr.map fun p => |p.1 * p.2|).sum + tauM amax := by
  apply mma_leaf U htc Pr hlen amax hA hB
  have hdot := mma_err U htc Pr amax ham0 hA hB
  rw [hlen] at hdot
  simp only [zero_add, abs_zero] at hdot
  have hsum := abs_sum_map_le Pr (fun p => p.1 * p.2)
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have ht1 := tauM_le ham0 ham
  have hfe : (0 : 𝕜) ≤ ((Dy.flushEta FloatFormat.fp32 false).toField : 𝕜) := by
    rw [Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have hS0 : 0 ≤ (Pr.map fun p => |p.1 * p.2|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hrs : rhoM * (Pr.map fun p => |p.1 * p.2|).sum ≤ (Pr.map fun p => |p.1 * p.2|).sum := by
    have := mul_le_mul_of_nonneg_right hr1 hS0; linarith
  have hfd : |(U.mma .bf16 0 Pr : 𝕜)| ≤ |(U.mma .bf16 0 Pr : 𝕜) - (Pr.map fun p => p.1 * p.2).sum| +
      |(Pr.map fun p => p.1 * p.2).sum| := by
    have := abs_add_le ((U.mma .bf16 0 Pr : 𝕜) - (Pr.map fun p => p.1 * p.2).sum) (Pr.map fun p => p.1 * p.2).sum
    simpa using this
  simp only [rhoM, tauM] at hrs ht1
  push_cast at hdot hrs ht1
  have h2 : (2 : 𝕜) ^ (100 : ℕ) * 3 + 1 ≤ 2 ^ (127 : ℕ) := by norm_num
  linarith

/-- `(1 + u)^(4 T) ≤ 2` for `T ≤ 1000`, and its excess over 1 at most `8 T u`. -/
theorem pow_bern (x : 𝕜) (hx : 0 ≤ x) : ∀ n : Nat, (1 + x) ^ n * (1 - n * x) ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := pow_bern x hx n
    have h0 : 0 ≤ (1 + x) ^ n := by positivity
    have e : (1 + x) ^ (n + 1) * (1 - ((n + 1 : ℕ) : 𝕜) * x) =
        (1 + x) ^ n * (1 - n * x) - (1 + x) ^ n * ((n + 1 : ℕ) * x * x) := by push_cast; ring
    rw [e]
    have : 0 ≤ (1 + x) ^ n * ((n + 1 : ℕ) * x * x) := by positivity
    linarith

theorem qT_le {T : Nat} (h4 : T ≤ 1000) :
    (1 + (u32 : 𝕜)) ^ (4 * T) ≤ 2 ∧ (1 + (u32 : 𝕜)) ^ (4 * T) - 1 ≤ 8 * T * u32 := by
  have hu := u32_eq (𝕜 := 𝕜)
  have hu0 := u32_nonneg (𝕜 := 𝕜)
  have hb := pow_bern (u32 : 𝕜) hu0 (4 * T)
  have hT : ((4 * T : ℕ) : 𝕜) * u32 ≤ 1 / 2 := by
    rw [hu]; push_cast
    have : (T : 𝕜) ≤ 1000 := by exact_mod_cast h4
    have h2 : (2 : 𝕜) ^ (-(24 : ℤ)) = 1 / 16777216 := by norm_num
    rw [h2]; nlinarith
  have hq0 : 0 ≤ (1 + (u32 : 𝕜)) ^ (4 * T) := by positivity
  have hq2 : (1 + (u32 : 𝕜)) ^ (4 * T) ≤ 2 := by nlinarith
  refine ⟨hq2, ?_⟩
  have h0 : (0 : 𝕜) ≤ ((4 * T : ℕ) : 𝕜) * u32 := by positivity
  have h1 : (1 + (u32 : 𝕜)) ^ (4 * T) - 1 ≤ (1 + u32) ^ (4 * T) * (((4 * T : ℕ) : 𝕜) * u32) := by nlinarith
  have h2 : (1 + (u32 : 𝕜)) ^ (4 * T) * (((4 * T : ℕ) : 𝕜) * u32) ≤ 2 * (((4 * T : ℕ) : 𝕜) * u32) :=
    mul_le_mul_of_nonneg_right hq2 h0
  push_cast at h1 h2
  linarith

/-- A chain's error bound: `(1+u)^(4T)` of the `4 T` `mma` errors, `(1+u)^(4T) - 1` of the
products' magnitudes `S`, and `4 T` roundings near zero. -/
def EchT (amax S : 𝕜) (T : Nat) : 𝕜 :=
  (1 + u32) ^ (4 * T) * (rhoM * S + 4 * T * tauM amax) + ((1 + u32) ^ (4 * T) - 1) * S +
    4 * T * (1 + u32) ^ (4 * T) * e32

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M : Nat} (hM : Mroom M) (h9T : 9 ≤ T) (h4 : T ≤ 1000)
include hF hz h9 hok hsok hM h9T h4

set_option maxRecDepth 20000 in
/-- An `mma`'s products: A's and B's fragment elements are their tile cells, pair by pair. -/
theorem prods_eqT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat} {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) (hn : n < T) {j : Nat} (hj : j < 4) :
    mmaPrT L M₀ c M T i s n j = (List.range 16).map fun kk =>
      (AvT M₀ (eval (aOfT L T c) baseAT) T (RAs s (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1)
          (64 * n + 16 * clsOf s + kk),
        AvT M₀ (eval (aOfT L T c) baseBT) T (RBs s (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boS s)
          (64 * n + 16 * clsOf s + kk)) := by
  obtain ⟨k, hA, hB, hbo, hsa, hsb, hia, hib, hna, hnb, hbs, hrow, hcl⟩ := op_infoT hl
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨rA, rB, cA, cB⟩ := hrow (i.val / 32) hw4
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  unfold mmaPrT
  apply List.map_congr_left
  intro kk hk'
  have hk16 : kk < 16 := List.mem_range.mp hk'
  generalize hR : (MmaShape.cAt (i.val % 32) j).1 = r at hr ⊢
  generalize hC : (MmaShape.cAt (i.val % 32) j).2 = cc at hc8 ⊢
  obtain ⟨la, ia, ra, ca, ua⟩ := a_arithT r hr kk hk16
  obtain ⟨lb, ib, rb, cb, ub⟩ := b_arithT k.bo hbo cc hc8 kk hk16
  have hopA : ∀ j' < (if 7 = 7 then 4 else 2), ∃ t, opTerm 7 j' (As, Bs, Cs) = some t ∧
      chosenT t = some (tcVar k.sa 4 (0 + j') k.na) := by
    intro j' hj'
    obtain ⟨t, ht, hc⟩ := hA j' (by simpa using hj')
    exact ⟨t, by simpa [opTerm] using ht, by simpa using hc⟩
  have hopB : ∀ j' < (if 8 = 7 then 4 else 2), ∃ t, opTerm 8 j' (As, Bs, Cs) = some t ∧
      chosenT t = some (tcVar k.sb 4 (k.bo + j') k.nb) := by
    intro j' hj'
    obtain ⟨t, ht, hc⟩ := hB j' (by simpa using hj')
    exact ⟨t, by simpa [opTerm] using ht, hc⟩
  obtain ⟨aA, hfa, heA⟩ := frag_at hF hz h9 hok hsok hM h9T h4 M₀ c i hl hn (Or.inl rfl) hsa hna (by simp) hopA la
    (by simp; omega)
  obtain ⟨aB, hfb, heB⟩ := frag_at hF hz h9 hok hsok hM h9T h4 M₀ c i hl hn (Or.inr rfl) hsb hnb (by simp; omega) hopB lb
    (by simp; omega)
  have eA : bfT M₀ aA = AvT M₀ (eval (aOfT L T c) baseAT) T (RAs s (i.val / 32) + r) (64 * n + 16 * clsOf s + kk) := by
    simp only [AvT]
    rw [← Int.toNat_natCast aA, heA, hia, if_pos rfl]
    obtain ⟨-, hlay, -⟩ := layout_at hsa hw4 ua
    obtain ⟨e1, e2⟩ := hlay hia
    try simp only [Nat.zero_add]
    rw [e1, e2, rA, cA, ra]
    apply congrArg (fun z : Int => bfT M₀ z.toNat)
    have ca' : ((coA (8 * (Sol.Tc.idxA r kk / 2) + Sol.Tc.laneA r kk / 4) : Nat) : Int) +
        ((2 * (Sol.Tc.laneA r kk % 4) + Sol.Tc.idxA r kk % 2 : Nat) : Int) = (kk : Int) := by exact_mod_cast ca
    push_cast at ca' ⊢; linear_combination 2 * ca'
  have eB : bfT M₀ aB = AvT M₀ (eval (aOfT L T c) baseBT) T (RBs s (i.val / 32) + cc + 8 * boS s)
      (64 * n + 16 * clsOf s + kk) := by
    simp only [AvT]
    rw [← Int.toNat_natCast aB, heB, hib]
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨-, -, hlay⟩ := layout_at hsb hw4 ub
    obtain ⟨e1, e2⟩ := hlay hib
    rw [e1, e2, rB, cB, rb]
    have cb' : ((coB (8 * (k.bo + Sol.Tc.idxB kk cc / 2) + Sol.Tc.laneB kk cc / 4) : Nat) : Int) +
        ((2 * (Sol.Tc.laneB kk cc % 4) + Sol.Tc.idxB kk cc % 2 : Nat) : Int) = (kk : Int) := by exact_mod_cast cb
    rw [hbs] at cb' ⊢
    apply congrArg (fun z : Int => bfT M₀ z.toNat)
    push_cast at cb' ⊢; linear_combination 2 * cb'
  show (fragA L M₀ c M T i s n _ _, fragB L M₀ c M T i s n _ _) = _
  simp only [fragA, fragB]
  rw [hfa, hfb, eA, eB]

/-- **One product leaf of a stored chain on the hardware**, for thread `o`: its `mma` element,
within `rhoM` of its k-chunk's magnitudes and `tauM` of its k-chunk's exact sum. `RA` and `RB` are
the chain's A and B rows. -/
theorem leaf_hwT (U : Unspecified 𝕜) (htc : MmaBf16 U) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128)
    {p : CP} (hp : p.ok = true) (hc : cpCellOK p = true) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hRA : RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1 < 64)
    (hRB : RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2 < 64)
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax)
    {s : Nat} (hs : s ∈ p.g) {k : Nat} (hk : k < T) :
    ∃ x : 𝕜, envPH U L M₀ c M T o (.warpValue s (6 + 16 * p.j + 256 * k) 0) = some (.num .fp32 (x : ExtReal 𝕜)) ∧
      |x - ((List.range 16).map fun kk =>
          AvT M₀ (eval (aOfT L T c) baseAT) T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1)
            (64 * k + 16 * clsOf s + kk) *
          AvT M₀ (eval (aOfT L T c) baseBT) T
            (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2)
            (64 * k + 16 * clsOf s + kk)).sum| ≤
        rhoM * ((List.range 16).map fun kk =>
          |AvT M₀ (eval (aOfT L T c) baseAT) T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1)
            (64 * k + 16 * clsOf s + kk) *
          AvT M₀ (eval (aOfT L T c) baseBT) T
            (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2)
            (64 * k + 16 * clsOf s + kk)|).sum + tauM amax := by
  obtain ⟨hloop, hbase, hrows, hperm, hj4⟩ := cpCell_parts hc
  have hM16 : T < M := by unfold Mroom Mmax at hM; omega
  obtain ⟨e, he⟩ := mma_some (M := M) (n := k) (hloop s hs) (hbase s hs) (by omega)
  obtain ⟨As, Bs, Cs⟩ := e
  have hw4 : o.val / 32 < 4 := by omega
  obtain ⟨hRA', hRB'⟩ := hrows _ hw4 s hs
  have hcl := cls_lt hperm hs
  have hPr := prods_eqT hF hz h9 hok hsok hM h9T h4 M₀ c o he hk hj4
  rw [hRA', show RBs s (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).2 + 8 * boS s =
    (RBs s (o.val / 32) + 8 * boS s) + (MmaShape.cAt (o.val % 32) p.j).2 by ring, hRB'] at hPr
  set Pr := mmaPrT L M₀ c M T o s k p.j with hPrdef
  have hlen : Pr.length = 16 := by rw [hPr]; simp
  have hkk : ∀ kk < 16, 64 * k + 16 * clsOf s + kk < 64 * T := by intro kk hkk; nlinarith
  have hA : ∀ q ∈ Pr, |q.1| ≤ amax := by
    intro q hq; rw [hPr] at hq
    obtain ⟨kk, hk', rfl⟩ := List.mem_map.mp hq
    exact hAel _ _ hRA (hkk kk (List.mem_range.mp hk'))
  have hB : ∀ q ∈ Pr, |q.2| ≤ amax := by
    intro q hq; rw [hPr] at hq
    obtain ⟨kk, hk', rfl⟩ := List.mem_map.mp hq
    exact hBel _ _ (by omega) (hkk kk (List.mem_range.mp hk'))
  have hS : (Pr.map fun q => |q.1 * q.2|).sum ≤ 2 ^ (100 : ℕ) := by
    have hle : ∀ x ∈ Pr.map (fun q => |q.1 * q.2|), x ≤ amax * amax := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      rw [abs_mul]
      exact mul_le_mul (hA q hq) (hB q hq) (abs_nonneg _) ham0
    have := List.sum_le_length_nsmul _ _ hle
    simp only [List.length_map, hlen, nsmul_eq_mul] at this
    have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
    have h3 : (16 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (100 : ℕ) := by norm_num
    push_cast at this
    nlinarith
  obtain ⟨x, hx, hxe⟩ := mma_leaf2T U htc Pr hlen amax ham0 ham hA hB hS
  refine ⟨x, ?_, ?_⟩
  · have e1 : (6 + 16 * p.j + 256 * k) % 16 = 6 := by omega
    have e2 : (6 + 16 * p.j + 256 * k) / 256 = k := by omega
    have e3 : (6 + 16 * p.j + 256 * k) / 16 % 16 = p.j := by omega
    simp only [envPH, e1, e2, e3, if_true, ← hPrdef, hx, Option.map_some]
  · rw [hPr] at hxe
    simpa only [List.map_map, Function.comp_def] using hxe

/-- The products' magnitudes over all of K. -/
def SrowT (M₀ : Mem 𝕜) (L : Launch 𝕜) (c : Fin L.nctaid.size) (T r cc : Nat) : 𝕜 :=
  ((List.range (64 * T)).map fun k => |AvT M₀ (eval (aOfT L T c) baseAT) T r k * AvT M₀ (eval (aOfT L T c) baseBT) T cc k|).sum

omit hF hz h9 hok hsok hM h9T h4 in
theorem SrowT_le (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {amax : 𝕜} (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (h4 : T ≤ 1000) {r cc : Nat} (hr : r < 64) (hcc : cc < 64)
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax) :
    0 ≤ SrowT M₀ L c T r cc ∧ SrowT M₀ L c T r cc ≤ 2 ^ (96 : ℕ) := by
  unfold SrowT
  constructor
  · exact List.sum_nonneg (fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hle : ∀ x ∈ (List.range (64 * T)).map (fun k => |AvT M₀ (eval (aOfT L T c) baseAT) T r k *
      AvT M₀ (eval (aOfT L T c) baseBT) T cc k|), x ≤ amax * amax := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [abs_mul]
    exact mul_le_mul (hAel r k hr (List.mem_range.mp hk)) (hBel cc k hcc (List.mem_range.mp hk)) (abs_nonneg _) ham0
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
  have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
  have hT' : (T : 𝕜) ≤ 1000 := by exact_mod_cast h4
  have hT : ((64 * T : ℕ) : 𝕜) ≤ 64000 := by push_cast; linarith
  have h3 : (64000 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (96 : ℕ) := by norm_num
  have h0 : (0 : 𝕜) ≤ amax * amax := by positivity
  nlinarith

/-- **A stored chain on the hardware**, thread `o`: an f32 value within `EchT` of the exact
row-times-row sum over all `64 T` columns. -/
theorem chain_hwT (U : Unspecified 𝕜) (htc : MmaBf16 U) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128)
    {p : CP} (hp : p.ok = true) (hc : cpCellOK p = true) (hrn : p.f = .fbin .add {} .f32)
    (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hRA : RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1 < 64)
    (hRB : RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2 < 64)
    (hAel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseAT) T r k| ≤ amax)
    (hBel : ∀ r k, r < 64 → k < 64 * T → |AvT M₀ (eval (aOfT L T c) baseBT) T r k| ≤ amax) :
    ∃ h : 𝕜, (p.build T).hwVal U (envPH U L M₀ c M T o) M₀ = some (.num .fp32 (h : ExtReal 𝕜)) ∧
      |h - CvalTT L M₀ c T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1)
          (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2)| ≤
        EchT amax (SrowT M₀ L c T (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1)
          (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2)) T := by
  obtain ⟨-, -, -, hperm, -⟩ := cpCell_parts hc
  generalize hRAe : RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1 = RA at hRA ⊢
  generalize hRBe : RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2 = RB at hRB ⊢
  let G : Nat → 𝕜 := fun k => AvT M₀ (eval (aOfT L T c) baseAT) T RA k * AvT M₀ (eval (aOfT L T c) baseBT) T RB k
  let Fx : Nat → Nat → 𝕜 := fun s k => ((List.range 16).map fun kk => G (64 * k + 16 * clsOf s + kk)).sum
  let Sx : Nat → Nat → 𝕜 := fun s k => ((List.range 16).map fun kk => |G (64 * k + 16 * clsOf s + kk)|).sum
  let fE : Var → 𝕜 := fun v => match v with
    | .warpValue s q _ => Fx s (q / 256)
    | _ => 0
  let δ : Var → 𝕜 := fun v => match v with
    | .warpValue s q _ => rhoM * Sx s (q / 256) + tauM amax
    | _ => 0
  have hdiv : ∀ k, (6 + 16 * p.j + 256 * k) / 256 = k := by
    obtain ⟨-, -, hj, -⟩ := CP.ok_parts hp; intro k; omega
  have hlf : ∀ v ∈ leaves (p.build T), envPH U L M₀ c M T o v = some (.num .fp32 ((hwR U L M₀ c M T o v : 𝕜) : ExtReal 𝕜)) ∧
      |hwR U L M₀ c M T o v - fE v| ≤ δ v := by
    intro v hv
    obtain ⟨s, hs, k, hk, rfl⟩ := mem_build_leaves hv
    obtain ⟨x, hx, hxe⟩ := leaf_hwT hF hz h9 hok hsok hM h9T h4 U htc M₀ c o hp hc amax ham0 ham
      (by rw [hRAe]; exact hRA) (by rw [hRBe]; exact hRB) hAel hBel hs hk
    rw [hRAe, hRBe] at hxe
    have hxv : hwR U L M₀ c M T o (.warpValue s (6 + 16 * p.j + 256 * k) 0) = x := by
      simp only [hwR, hx, Option.bind_some, FP.ofVal]; rfl
    refine ⟨by rw [hxv, hx], ?_⟩
    rw [hxv]
    simp only [fE, δ, Fx, Sx, hdiv, G]
    exact hxe
  have hsumE : ((leaves (p.build T)).map fE).sum = CvalTT L M₀ c T RA RB := by
    rw [build_leaves]
    simp only [fE, hdiv]
    rw [regroup G hperm T]
    simp only [CvalTT, G]
  have hsumD : ((leaves (p.build T)).map δ).sum = rhoM * SrowT M₀ L c T RA RB + 4 * T * tauM amax := by
    rw [build_leaves]
    simp only [δ, hdiv]
    obtain ⟨hg4, -⟩ := CP.ok_parts hp
    have e1 : ∀ k, (p.g.map fun s => rhoM * Sx s k + tauM amax).sum =
        rhoM * (p.g.map fun s => Sx s k).sum + 4 * tauM amax := by
      intro k
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp [hg4]
      try ring
    simp only [e1]
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp only [Sx]
    rw [regroup (fun k => |G k|) hperm T]
    simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, SrowT, G]
    ring
  have hsumA : ((leaves (p.build T)).map fun v => |fE v|).sum ≤ SrowT M₀ L c T RA RB := by
    rw [build_leaves]
    simp only [fE, hdiv]
    have hle : ((List.range T).map fun k => (p.g.map fun s => |Fx s k|).sum).sum ≤
        ((List.range T).map fun k => (p.g.map fun s => Sx s k).sum).sum := by
      apply List.sum_le_sum
      intro k _
      apply List.sum_le_sum
      intro s _
      exact abs_sum_map_le _ _
    simp only [Sx] at hle
    rw [regroup (fun k => |G k|) hperm T] at hle
    simpa only [SrowT, G, abs_mul] using hle
  obtain ⟨htr, hnod, hht⟩ := build_tree hp hrn T
  obtain ⟨hq2, hq1⟩ := qT_le (𝕜 := 𝕜) h4
  have hq0 : (1 : 𝕜) ≤ (1 + u32) ^ (4 * T) := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
  obtain ⟨hS0, hS1⟩ := SrowT_le M₀ c ham0 ham h4 hRA hRB hAel hBel
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 := tauM_le ham0 ham
  have ht0 : (0 : 𝕜) ≤ tauM amax := by
    simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hTr : (T : 𝕜) ≤ 1000 := by exact_mod_cast h4
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hA0 : 0 ≤ ((leaves (p.build T)).map fun v => |fE v|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hov : (1 + u32) ^ (4 * T) * (((leaves (p.build T)).map δ).sum + ((leaves (p.build T)).map fun v => |fE v|).sum)
      + (nodes (p.build T) : 𝕜) * (1 + u32) ^ (4 * T) * e32 ≤ FloatFormat.fp32.maxFinite := by
    rw [hsumD, hnod]
    push_cast
    generalize (1 + (u32 : 𝕜)) ^ (4 * T) = q at *
    generalize (rhoM : 𝕜) = ρ at *
    generalize tauM amax = τ at *
    generalize (e32 : 𝕜) = e at *
    generalize SrowT M₀ L c T RA RB = S at *
    generalize ((leaves (p.build T)).map fun v => |fE v|).sum = A at *
    have hT0 : (0 : 𝕜) ≤ T := by positivity
    have h1 : ρ * S + 4 * T * τ + A ≤ 2 * 2 ^ (96 : ℕ) + 4000 := by nlinarith
    have h1' : 0 ≤ ρ * S + 4 * T * τ + A := by positivity
    have h2 : q * (ρ * S + 4 * T * τ + A) ≤ 2 * (2 * 2 ^ (96 : ℕ) + 4000) :=
      mul_le_mul hq2 h1 h1' (by norm_num)
    have hqe : q * e ≤ 2 := by nlinarith
    have h3 : 4 * T * (q * e) ≤ 4000 * 2 := by
      have : 0 ≤ q * e := by positivity
      nlinarith
    have h96 : 2 * (2 * (2 : 𝕜) ^ (96 : ℕ) + 4000) + 8000 ≤ 2 ^ (127 : ℕ) := by norm_num
    nlinarith
  obtain ⟨w, h, hw, hof, herr, hnum⟩ := tree_hw U (fE := fE) (fH := hwR U L M₀ c M T o) (δ := δ)
    (4 * T) (p.build T) htr hht hlf hov
  have hwn := hnum (by rw [hnod]; omega)
  subst hwn
  refine ⟨h, hw, ?_⟩
  rw [hsumE, hsumD, hnod] at herr
  unfold EchT
  push_cast at herr ⊢
  have : ((1 + (u32 : 𝕜)) ^ (4 * T) - 1) * ((leaves (p.build T)).map fun v => |fE v|).sum ≤
      ((1 + u32) ^ (4 * T) - 1) * SrowT M₀ L c T RA RB :=
    mul_le_mul_of_nonneg_left hsumA (by linarith)
  linarith

end Launch

end Sol.TcAnyM.ThreadM
