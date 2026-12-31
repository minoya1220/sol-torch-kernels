import Sol.TcAnyM.OutChainT
import Reconstruct.Bridge

/-! # A stored chain's value: the exact sum of its products

An f32 add chain over `0` whose summands are finite f32 values is their exact sum (`chain_eval`,
`chainR_eval`); a store chain's value is the sum of its products over its occurrences and sites
(`build_eval`). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem scalar_zeroT : FP.scalar (𝕜 := 𝕜) .f32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  simp only [FP.scalar, FTy.packed, FTy.fmt, Bool.false_eq_true, ↓reduceIte]
  simp [FP.ofVal, FP.ofBits, FloatBits.decode, FP.negInf, FP.posInf, Spec.Numerics.FloatFormat.fp32,
    FloatBits.width]

theorem scalar_num (x : 𝕜) : FP.scalar (𝕜 := 𝕜) .f32 (.num .fp32 (x : ExtReal 𝕜)) = some (x : ExtReal 𝕜) := by
  simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]

theorem add_step {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {md : FMods} (hm : md.sat = false)
    {a b : SymTerm} {u w : Val 𝕜} {x y : 𝕜} (ha : a.evalVal env M = some u) (hb : b.evalVal env M = some w)
    (hu : FP.scalar .f32 u = some (x : ExtReal 𝕜)) (hw : FP.scalar .f32 w = some (y : ExtReal 𝕜)) :
    (SymTerm.app2 (.fbin .add md .f32) a b).evalVal env M = some (.num .fp32 ((x + y : 𝕜) : ExtReal 𝕜)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind]
  rw [ha, Option.bind_some, hb, Option.bind_some,
    PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M .add md hm .f32 rfl, hu, hw]
  rfl

/-- A right-nested chain's value. -/
theorem chain_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {md : FMods} (hm : md.sat = false)
    (F : SymTerm → 𝕜) : ∀ L : List SymTerm,
    (∀ t ∈ L, t.evalVal env M = some (.num .fp32 ((F t : 𝕜) : ExtReal 𝕜))) →
    ∃ u, (chainOf (.fbin .add md .f32) L (.const 0)).evalVal env M = some u ∧
      FP.scalar .f32 u = some (((L.map F).sum : 𝕜) : ExtReal 𝕜)
  | [], _ => ⟨_, rfl, by simpa using scalar_zeroT⟩
  | t :: L, h => by
    obtain ⟨u, hu, hsu⟩ := chain_eval hm F L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨_, add_step hm (h t (by simp)) hu (scalar_num _) hsu, ?_⟩
    rw [List.map_cons, List.sum_cons]; exact scalar_num _

/-- A left-nested chain's value. -/
theorem chainR_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {md : FMods} (hm : md.sat = false)
    (F : SymTerm → 𝕜) : ∀ L : List SymTerm,
    (∀ t ∈ L, t.evalVal env M = some (.num .fp32 ((F t : 𝕜) : ExtReal 𝕜))) →
    ∃ u, (chainOfR (.fbin .add md .f32) L (.const 0)).evalVal env M = some u ∧
      FP.scalar .f32 u = some (((L.map F).sum : 𝕜) : ExtReal 𝕜)
  | [], _ => ⟨_, rfl, by simpa using scalar_zeroT⟩
  | t :: L, h => by
    obtain ⟨u, hu, hsu⟩ := chainR_eval hm F L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨_, add_step hm hu (h t (by simp)) hsu (scalar_num _), ?_⟩
    rw [List.map_cons, List.sum_cons, add_comm]; exact scalar_num _

theorem mem_canon {g : List Nat} {j : Nat} : ∀ {n : Nat} {t : SymTerm}, t ∈ canon g j n →
    ∃ s ∈ g, ∃ k < n, t = pvT s j k
  | 0, _, h => by simp [canon] at h
  | n + 1, t, h => by
    simp only [canon, List.mem_append, grp, List.mem_map] at h
    rcases h with ⟨s, hs, rfl⟩ | h
    · exact ⟨s, hs, n, by omega, rfl⟩
    · obtain ⟨s, hs, k, hk, rfl⟩ := mem_canon h
      exact ⟨s, hs, k, by omega, rfl⟩

/-- The sum over `canon`: occurrences below `n`, sites of `g`. -/
theorem sum_canon (g : List Nat) {j : Nat} (hj : j < 16) (G : Nat → Nat → 𝕜) : ∀ n,
    ((canon g j n).map fun t => G (siteOf t) (t |> fun t => match t with
      | .var (.warpValue _ p _) => p / 256 | _ => 0)).sum =
      ((List.range n).map fun k => (g.map fun s => G s k).sum).sum
  | 0 => by simp [canon]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← sum_canon g hj G n]
    simp only [canon, grp, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [add_comm]
    congr 2
    apply List.map_congr_left
    intro s _
    simp only [Function.comp, siteOf, pvT]
    congr 1
    omega

/-- **A store chain's value**: the sum of `F` over its products, occurrences below `n` and its four
sites, when each product item has the f32 value `F`. -/
theorem build_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {p : CP} (hp : p.ok = true) (n : Nat)
    (F : Nat → Nat → 𝕜)
    (hF : ∀ s ∈ p.g, ∀ k < n, env (.warpValue s (6 + 16 * p.j + 256 * k) 0) = some (.num .fp32 ((F s k : 𝕜) : ExtReal 𝕜))) :
    ∃ u, (p.build n).evalVal env M = some u ∧
      FP.scalar .f32 u = some ((((List.range n).map fun k => (p.g.map fun s => F s k).sum).sum : 𝕜) : ExtReal 𝕜) := by
  obtain ⟨-, -, -, md, hf, hm⟩ := CP.ok_parts hp
  let H : SymTerm → 𝕜 := fun t => F (siteOf t) (match t with | .var (.warpValue _ p _) => p / 256 | _ => 0)
  have hL : ∀ t ∈ canon p.g p.j n, t.evalVal env M = some (.num .fp32 ((H t : 𝕜) : ExtReal 𝕜)) := by
    intro t ht
    obtain ⟨s, hs, k, hk, rfl⟩ := mem_canon ht
    have e : (6 + 16 * p.j + 256 * k) / 256 = k := by
      have := (CP.ok_parts hp).2.2.1; omega
    simp only [H, pvT, SymTerm.evalVal, siteOf, e]
    exact hF s hs k hk
  have hsum := sum_canon p.g (CP.ok_parts hp).2.2.1 F n
  simp only [CP.build, chainB, hf]
  split
  · obtain ⟨u, hu, hs⟩ := chainR_eval hm H _ hL
    exact ⟨u, hu, by rw [hs, ← hsum]⟩
  · obtain ⟨u, hu, hs⟩ := chain_eval hm H _ hL
    exact ⟨u, hu, by rw [hs, ← hsum]⟩

end Sol.TcAnyM
