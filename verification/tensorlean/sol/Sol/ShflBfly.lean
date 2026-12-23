import PtxSem.Semantics.WarpStep
open PtxSem.Semantics

/-! One `shfl.sync.bfly` on TensorLean's concrete warp semantics (`performCollective`): when the 32
lanes of a warp wait at `shfl.sync.bfly.b32 d, a, k, 31, mask` with a constant lane mask `0 ≤ k < 32`
(the row-sum kernel's five shuffles use 1, 2, 4, 8, 16), lane `l` receives lane `l ^ k`'s `a`.
This is the per-step value fact a shuffle rule needs. It is not wired into the grid soundness theorem,
which still excludes collectives; see "Reduction attempt" in VERIFICATION.md. -/
namespace Sol.ShflBfly

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem lookup_shift {β : Type} (g : Nat → β) (j : Nat) :
    ∀ (L : List Nat), (L.map fun x => (x + 1, g x)).lookup (j + 1) = (L.map fun x => (x, g x)).lookup j
  | [] => rfl
  | x :: L => by
    have ih := lookup_shift g j L
    by_cases h : j = x
    · subst h; simp [List.lookup]
    · have h' : ¬ (j + 1 = x + 1) := by omega
      simp [List.lookup, h, h', ih]

theorem lookup_range_map {β : Type} (f : Nat → β) :
    ∀ (n j : Nat), j < n → ((List.range n).map fun l => (l, f l)).lookup j = some (f j) := by
  intro n
  induction n generalizing f with
  | zero => intro j h; omega
  | succ n ih =>
    intro j hj
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    by_cases h0 : j = 0
    · subst h0; simp [List.lookup]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := ih (fun l => f (l + 1)) j' (by omega)
      have h2 := lookup_shift (fun x => f (x + 1)) j' (List.range n)
      simp only [List.lookup, Function.comp_def]
      simp only [show ((j' + 1 == 0) = false) by simp]
      rw [h2, h1]

theorem mapM_ok {α β ε : Type} (g : α → Except ε β) (h : α → β) :
    ∀ (l : List α), (∀ x ∈ l, g x = .ok (h x)) → l.mapM g = .ok (l.map h)
  | [], _ => rfl
  | x :: l, hx => by
    have h1 := hx x (by simp)
    have h2 := mapM_ok g h l (fun y hy => hx y (by simp [hy]))
    simp [List.mapM_cons, h1, h2]
    rfl

theorem filterMap_eq_map_of {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, hx => by
    have h2 := filterMap_eq_map_of f g l (fun y hy => hx y (by simp [hy]))
    simp [List.filterMap_cons, hx x (by simp), h2]

theorem lane_mod (base l : Nat) (hb : base % 32 = 0) (hl : l < 32) : (base + l) % 32 = l := by omega

/-- Lane `l` of a full warp at a butterfly shuffle gets lane `l ^ k`'s operand `a`; nothing else in
the thread changes (no predicate output), and the shared state is untouched. -/
theorem bfly_perform (L : Launch 𝕜) (sh : CTAShared 𝕜) (base : Nat) (hb : base % 32 = 0)
    (w : Nat → Waiting 𝕜) (d : Reg B32) (a : Operand B32) (k : Int) (hk0 : 0 ≤ k) (hk : k < 32)
    (m : Operand B32) (hw : ∀ l, (w l).instr = .shfl .bfly d none a (.imm k) (.imm 31) m) :
    performCollective L ((List.range 32).map fun l => (base + l, w l)) sh =
      .ok ((List.range 32).map (fun l => (base + l, (w l).th.set d ((w (l ^^^ k.toNat)).th.eval a))), sh) := by
  unfold performCollective
  simp only [List.head?_map, List.head?_range]
  rw [if_neg (by decide : ¬ (32:ℕ) = 0)]
  simp only [Option.map, Nat.add_zero]
  rw [hw 0]
  dsimp only
  rw [filterMap_eq_map_of _ (fun x : Nat × Waiting 𝕜 => (x.1 % 32, x.2.th.eval a)) _ (by
    intro x hxm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hxm
    simp [hw l])]
  have hsrc : ((List.range 32).map fun l => (base + l, w l)).map
      (fun x : Nat × Waiting 𝕜 => (x.1 % 32, x.2.th.eval a)) = (List.range 32).map fun l => (l, (w l).th.eval a) := by
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro l hl
    simp [lane_mod base l hb (List.mem_range.mp hl)]
  rw [hsrc]
  have hkt : (k % 2 ^ 32).toNat % 32 = k.toNat := by omega
  have hx : ∀ l, l < 32 → l ^^^ k.toNat < 32 := fun l hl =>
    Nat.xor_lt_two_pow (n := 5) (by simpa using hl) (by omega)
  rw [mapM_ok _ (fun x => (x.1, x.2.th.set d ((w (x.1 % 32 ^^^ k.toNat)).th.eval a)))]
  · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    have hl' : l < 32 := List.mem_range.mp hl
    simp [lane_mod base l hb hl']
  · intro x hxm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hxm
    have hl' : l < 32 := List.mem_range.mp hl
    have hk1 : (w l).th.int? (Operand.imm k : Operand B32) = some k := by
      simp only [Thread.int?, Thread.eval]
      show some (k % 2 ^ 32) = some k
      rw [Int.emod_eq_of_lt hk0 (by omega)]
    have h31 : (w l).th.int? (Operand.imm 31 : Operand B32) = some 31 := by
      simp only [Thread.int?, Thread.eval]
      rfl
    have hxl := hx l hl'
    have hle : l ^^^ k.toNat ≤ 31 := by omega
    simp only [hw l, hk1, h31, lane_mod base l hb hl']
    have e1 : k.toNat % 32 = k.toNat := by omega
    have e2 : (31 : Int).toNat = 31 := rfl
    simp only [e1, e2, show 31 / 256 % 32 = 0 by decide, show 31 % 32 = 31 by decide, Nat.and_zero,
      show (31 ^^^ 0) = 31 by decide, show (31 &&& 31) = 31 by decide, Nat.zero_or, hle, decide_true,
      ↓reduceIte, Int.toNat_natCast]
    rw [lookup_range_map (fun l => (w l).th.eval a) 32 _ hxl]
    rfl

end Sol.ShflBfly
