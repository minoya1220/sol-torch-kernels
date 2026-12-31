import Sol.TcAnyM.StwInvT

/-! # The stored sums for `T` tiles

Each recorded store value of the drain for `T0` tiles is a pair of add chains over `0`, the first
left- or right-nested, whose summands are the products of four `mma` sites at one output element, at
occurrences `T0 - 1` down to `0` (`canon`; checked by the kernel, `outShape_ok`). Extending by `m`
multiples of three trips gives the same chains at occurrences `T0 + 3 m - 1` down to `0`
(`extV_canon`). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- The product item of site `s`, output element `j`, occurrence `n`. -/
def pvT (s j n : Nat) : SymTerm := .var (.warpValue s (6 + 16 * j + 256 * n) 0)

/-- One occurrence's products, site by site. -/
def grp (g : List Nat) (j n : Nat) : List SymTerm := g.map fun s => pvT s j n

/-- Occurrences `n - 1` down to `0`, newest first. -/
def canon (g : List Nat) (j : Nat) : Nat → List SymTerm
  | 0 => []
  | n + 1 => grp g j n ++ canon g j n

/-- The chain of `f` on `0`, left-nested when `b`. -/
def chainB (b : Bool) (f : Fn2) (L : List SymTerm) : SymTerm :=
  if b then chainOfR f L (.const 0) else chainOf f L (.const 0)

/-- A chain's parameters: nesting, add, sites, element. -/
structure CP where
  b : Bool
  f : Fn2
  g : List Nat
  j : Nat
deriving DecidableEq

/-- The chain these parameters build with `n` occurrences. -/
def CP.build (p : CP) (n : Nat) : SymTerm := chainB p.b p.f (canon p.g p.j n)

/-- The conditions the algebra needs: four sites in the loop, a small element, an f32 add. -/
def CP.ok (p : CP) : Bool :=
  p.g.length == 4 && p.g.all (fun s => decide (399 ≤ s)) && decide (p.j < 16) &&
    (match p.f with | .fbin .add md .f32 => !md.sat | _ => false)

theorem rn_pvT {s j n d : Nat} (hs : 399 ≤ s) (hj : j < 16) :
    rn (ρL (256 * d)) (pvT s j n) = pvT s j (n + d) := by
  have hm : movedW s (6 + 16 * j + 256 * n) := ⟨hs, by omega⟩
  simp only [pvT, rn_var, ρL, if_pos hm]
  rw [show 6 + 16 * j + 256 * n + 256 * d = 6 + 16 * j + 256 * (n + d) by ring]

theorem grp_rn {g : List Nat} {j : Nat} (hg : ∀ s ∈ g, 399 ≤ s) (hj : j < 16) (n d : Nat) :
    (grp g j n).map (rn (ρL (256 * d))) = grp g j (n + d) := by
  simp only [grp, List.map_map]
  apply List.map_congr_left
  intro s hs
  exact rn_pvT (hg s hs) hj

theorem preB_canon {g : List Nat} {j : Nat} (hg : ∀ s ∈ g, 399 ≤ s) (hj : j < 16) (n : Nat) :
    ∀ k, preB (grp g j n) k ++ canon g j (n + 1) = canon g j (n + 1 + k)
  | 0 => by simp [preB]
  | k + 1 => by
    simp only [preB, List.append_assoc]
    rw [preB_canon hg hj n k, grp_rn hg hj n (k + 1)]
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]
    simp only [canon]
    rw [show n + (k + 1) = n + 1 + k by omega]

theorem grp_len {g : List Nat} (hg : g.length = 4) (j n : Nat) : (grp g j n).length = 4 := by
  simp [grp, hg]

theorem canon_len {g : List Nat} (hg : g.length = 4) (j : Nat) : ∀ n, (canon g j n).length = 4 * n
  | 0 => rfl
  | n + 1 => by simp only [canon, List.length_append, grp_len hg, canon_len hg j n]; ring

theorem topK_canon {g : List Nat} (hg : g.length = 4) (j n : Nat) : topK (canon g j (n + 1)) = 4 := by
  simp only [topK, canon_len hg]; omega

theorem take_canon {g : List Nat} (hg : g.length = 4) (j n : Nat) : (canon g j (n + 1)).take 4 = grp g j n := by
  simp only [canon]; rw [List.take_append_of_le_length (by rw [grp_len hg])]
  exact List.take_of_length_le (by rw [grp_len hg])

theorem drop_canon {g : List Nat} (hg : g.length = 4) (j n : Nat) : (canon g j (n + 1)).drop 4 = canon g j n := by
  simp only [canon]
  rw [List.drop_append_of_le_length (by rw [grp_len hg]), List.drop_of_length_le (by rw [grp_len hg])]
  rfl

theorem shape_canon {g : List Nat} (hg4 : g.length = 4) (hg : ∀ s ∈ g, 399 ≤ s) {j : Nat} (hj : j < 16)
    (n : Nat) : accShapeB (canon g j (n + 2)) = true := by
  simp only [accShapeB, topK_canon hg4, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by rw [canon_len hg4]; omega, ?_⟩
  rw [listEqB_iff, take_canon hg4, drop_canon hg4, take_canon hg4, Nat.sub_self, List.drop_zero]
  have := grp_rn hg hj n 1
  rw [Nat.mul_one] at this
  rw [this]

theorem accExtL_canon {g : List Nat} (hg4 : g.length = 4) (hg : ∀ s ∈ g, 399 ≤ s) {j : Nat} (hj : j < 16)
    (n m : Nat) : accExtL m (canon g j (n + 2)) = canon g j (n + 2 + 3 * m) := by
  simp only [accExtL, topK_canon hg4, take_canon hg4, drop_canon hg4]
  rw [show 768 * m = 256 * (3 * m) by ring, grp_rn hg hj, List.append_assoc, preB_canon hg hj n (3 * m)]
  rw [show n + 2 + 3 * m = (n + 1 + 3 * m) + 1 by omega]
  simp only [canon]

theorem chainOf_cons (f : Fn2) (s : SymTerm) (L : List SymTerm) (b : SymTerm) :
    chainOf f (s :: L) b = .app2 f s (chainOf f L b) := rfl

theorem chainOfR_cons (f : Fn2) (s : SymTerm) (L : List SymTerm) (b : SymTerm) :
    chainOfR f (s :: L) b = .app2 f (chainOfR f L b) s := rfl

theorem canon_cons (g : List Nat) (hg : g.length = 4) (j n : Nat) :
    ∃ s L, canon g j (n + 1) = s :: L := by
  match g, hg with
  | a :: _, _ => exact ⟨pvT a j n, _, rfl⟩

theorem accExt_canon {f : Fn2} {g : List Nat} (hg4 : g.length = 4) (hg : ∀ s ∈ g, 399 ≤ s) {j : Nat}
    (hj : j < 16) (n m : Nat) :
    accExt m (chainOf f (canon g j (n + 2)) (.const 0)) = some (chainOf f (canon g j (n + 2 + 3 * m)) (.const 0)) := by
  obtain ⟨s, L, hL⟩ := canon_cons g hg4 j (n + 1)
  rw [hL, chainOf_cons, accExt_app2, ← chainOf_cons, ← hL, chainL_chainOf, shape_canon hg4 hg hj]
  simp only [Bool.true_and, show symTermEq (.const 0) (.const 0) = true from (symTermEq_iff _ _).mpr rfl,
    ite_true, accExtL_canon hg4 hg hj]

theorem accExtM_canon {f : Fn2} {g : List Nat} (hg4 : g.length = 4) (hg : ∀ s ∈ g, 399 ≤ s) {j : Nat}
    (hj : j < 16) (n m : Nat) :
    accExtM m (chainOfR f (canon g j (n + 2)) (.const 0)) = some (chainOfR f (canon g j (n + 2 + 3 * m)) (.const 0)) := by
  obtain ⟨s, L, hL⟩ := canon_cons g hg4 j (n + 1)
  rw [hL, chainOfR_cons, accExtM_app2, ← chainOfR_cons, ← hL, chainR_chainOfR, shape_canon hg4 hg hj]
  simp only [Bool.true_and, show symTermEq (.const 0) (.const 0) = true from (symTermEq_iff _ _).mpr rfl,
    ite_true, accExtL_canon hg4 hg hj]

theorem CP.ok_parts {p : CP} (h : p.ok = true) :
    p.g.length = 4 ∧ (∀ s ∈ p.g, 399 ≤ s) ∧ p.j < 16 ∧ ∃ md, p.f = .fbin .add md .f32 ∧ md.sat = false := by
  obtain ⟨b, f, g, j⟩ := p
  simp only [CP.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  split at h4
  · rename_i md; exact ⟨md, rfl, by simpa using h4⟩
  · cases h4

theorem isAcc_build {p : CP} (h : p.ok = true) (n : Nat) : IsAcc (p.build (n + 1)) = true := by
  obtain ⟨hg4, -, -, md, hf, -⟩ := CP.ok_parts h
  obtain ⟨s, L, hL⟩ := canon_cons p.g hg4 p.j n
  simp only [CP.build, chainB, hL, hf]
  split <;> rfl

theorem accExtB_build {p : CP} (h : p.ok = true) (n m : Nat) :
    accExtB p.b m (p.build (n + 2)) = some (p.build (n + 2 + 3 * m)) := by
  obtain ⟨hg4, hg, hj, -⟩ := CP.ok_parts h
  simp only [CP.build, chainB, accExtB]
  cases p.b
  · simp only [Bool.false_eq_true, if_false]; exact accExt_canon hg4 hg hj n m
  · simp only [ite_true]; exact accExtM_canon hg4 hg hj n m

/-- A store value: a pack of two chains, the second right-nested. -/
def packV (q : PackTy) (p1 p2 : CP) (n : Nat) : SymTerm := .app2 (.pack q) (p1.build n) (p2.build n)

theorem extV_pack {q : PackTy} {p1 p2 : CP} (h1 : p1.ok = true) (h2 : p2.ok = true) (hb : p2.b = false)
    {n : Nat} (hn : 2 ≤ n) (hx : exclB (packV q p1 p2 n) = true) (m : Nat) :
    extV m (packV q p1 p2 n) = packV q p1 p2 (n + 3 * m) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  apply extV_of (b := p1.b) _ hx
  simp only [packV, valExt]
  rw [if_pos (by rw [isAcc_build h1 (n + 1), isAcc_build h2 (n + 1)]; rfl), accExtB_build h1]
  have := accExtB_build h2 n m
  rw [hb] at this
  simp only [accExtB, Bool.false_eq_true, if_false] at this
  rw [this]

/-! ## The recorded values' parameters -/

/-- The site of a product item. -/
def siteOf : SymTerm → Nat
  | .var (.warpValue s _ _) => s
  | _ => 0

/-- The element of a product item. -/
def elemOf : SymTerm → Nat
  | .var (.warpValue _ p _) => p / 16 % 16
  | _ => 0

/-- A chain's parameters, read off its newest four summands. -/
def readCP (b : Bool) (x : SymTerm) : Option CP :=
  match x with
  | .app2 f _ _ =>
    let L := if b then (chainR f x).1 else (chainL f x).1
    some ⟨b, f, (L.take 4).map siteOf, elemOf (L.headD .unknown)⟩
  | _ => none

/-- A store value's description: the pack type and both chains' parameters. -/
def readV (v : SymTerm) : Option (PackTy × CP × CP) :=
  match v with
  | .app2 (.pack q) X1 X2 =>
    let b := valOKB true v && !valOKB false v
    match readCP b X1, readCP false X2 with
    | some p1, some p2 => some (q, p1, p2)
    | _, _ => none
  | _ => none

/-- Every recorded store value is such a pack of chains with `n` occurrences. -/
def outShapeB (n : Nat) (stw : List (Nat × SymTerm × SymTerm)) : Bool :=
  stw.all fun e => match readV e.2.2 with
    | some (q, p1, p2) => p1.ok && p2.ok && !p2.b && exclB e.2.2 && symTermEq e.2.2 (packV q p1 p2 n)
    | none => false

set_option maxRecDepth 100000 in
theorem outShape9 : outShapeB 9 stw9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem outShape10 : outShapeB 10 stw10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem outShape11 : outShapeB 11 stw11 = true := by decide +kernel

theorem outShape_of {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : outShapeB T0 (stwOf T0) = true := by
  rcases hT0 with rfl | rfl | rfl
  · exact outShape9
  · exact outShape10
  · exact outShape11

/-- **The extended store values.** Each entry of `stwExt m (stwOf T0)` stores a pack of two add
chains over the products of four sites at one element, at occurrences `T0 + 3 m - 1` down to `0`. -/
theorem stwExt_canon {T0 m : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {s : Nat} {A V : SymTerm}
    (h : (stwExt m (stwOf T0)).lookup s = some (A, V)) :
    ∃ q p1 p2, p1.ok = true ∧ p2.ok = true ∧ p2.b = false ∧ V = packV q p1 p2 (T0 + 3 * m) ∧
      ∃ V0, (stwOf T0).lookup s = some (A, V0) ∧ readV V0 = some (q, p1, p2) := by
  obtain ⟨A0, V0, h0, rfl, rfl⟩ : ∃ A0 V0, (stwOf T0).lookup s = some (A0, V0) ∧ A0 = A ∧ extV m V0 = V := by
    generalize stwOf T0 = l at h
    induction l with
    | nil => simp [stwExt] at h
    | cons e l ih =>
      obtain ⟨s', A', V'⟩ := e
      simp only [stwExt, List.map_cons, List.lookup_cons] at h ih ⊢
      by_cases hs : s = s'
      · subst hs
        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨A', V', ⟨rfl, rfl⟩, h.1, h.2⟩
      · have : (s == s') = false := by simpa using hs
        simp only [this] at h ⊢
        exact ih h
  have hall := List.all_eq_true.mp (outShape_of hT0) _ (lookup_memQ h0)
  simp only at hall
  split at hall
  · rename_i q p1 p2 hrd
    simp only [Bool.and_eq_true, Bool.not_eq_true', symTermEq_iff] at hall
    obtain ⟨⟨⟨⟨h1, h2⟩, hb⟩, hx⟩, he⟩ := hall
    refine ⟨q, p1, p2, h1, h2, hb, ?_, V0, h0, hrd⟩
    rw [he] at hx ⊢
    exact extV_pack h1 h2 hb (by rcases hT0 with rfl | rfl | rfl <;> omega) hx m
  · cases hall

end Sol.TcAnyM
