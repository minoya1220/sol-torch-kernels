import Sol.TcAnyM.TabM
import Sol.TcAnyS.TripRel

/-! # Accumulator chains three trips apart

An accumulator holds a chain `s₁ + (s₂ + (… + (s_n + 0)))` of one add, newest summand outermost,
four summands a trip, the summands of a trip those of the trip before renamed by 256 places. Three
trips on, the chain has twelve more summands: the trip in progress renamed by `768 m`, the `3 m`
trips since renamed copies of the last whole trip, then the old chain. `accExt m x` computes that
chain from `x` alone. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- The summands of a chain of `f`, newest first, and what is below them. -/
def chainL (f : Fn2) : SymTerm → List SymTerm × SymTerm
  | .app2 g s r => if g == f then ((s :: (chainL f r).1), (chainL f r).2) else ([], .app2 g s r)
  | x => ([], x)

/-- The chain of `f` with summands `L` (newest first) on `b`. -/
def chainOf (f : Fn2) : List SymTerm → SymTerm → SymTerm
  | [], b => b
  | s :: L, b => .app2 f s (chainOf f L b)

/-- Copies of the trip `G` renamed by 256, 512, …, `256 n` places, the farthest first. -/
def preB (G : List SymTerm) : Nat → List SymTerm
  | 0 => []
  | j + 1 => G.map (rn (ρL (256 * (j + 1)))) ++ preB G j

/-- Lists of terms equal, as a Boolean the kernel evaluates. -/
def listEqB : List SymTerm → List SymTerm → Bool
  | [], [] => true
  | a :: l, b :: l' => symTermEq a b && listEqB l l'
  | _, _ => false

theorem listEqB_iff : ∀ l l' : List SymTerm, listEqB l l' = true ↔ l = l'
  | [], [] => by simp [listEqB]
  | [], _ :: _ => by simp [listEqB]
  | _ :: _, [] => by simp [listEqB]
  | a :: l, b :: l' => by simp [listEqB, symTermEq_iff, listEqB_iff l l']

/-- The summands of the trip in progress: `(L.length - 1) % 4 + 1` of them (a whole trip is four). -/
def topK (L : List SymTerm) : Nat := (L.length - 1) % 4 + 1

/-- The chain's shape: a whole trip below the trip in progress, the trip in progress the next trip's
oldest summands. -/
def accShapeB (L : List SymTerm) : Bool :=
  decide (topK L + 4 ≤ L.length) &&
    listEqB (L.take (topK L)) (((L.drop (topK L)).take 4).map (rn (ρL 256)) |>.drop (4 - topK L))

/-- The summands three trips on, `m` times. -/
def accExtL (m : Nat) (L : List SymTerm) : List SymTerm :=
  (L.take (topK L)).map (rn (ρL (768 * m))) ++ preB ((L.drop (topK L)).take 4) (3 * m) ++ L.drop (topK L)

/-- The accumulator three trips on, `m` times, where `x` has the shape. -/
def accExt (m : Nat) (x : SymTerm) : Option SymTerm :=
  match x with
  | .app2 f _ _ =>
    if accShapeB (chainL f x).1 && symTermEq (chainL f x).2 (.const 0) then
      some (chainOf f (accExtL m (chainL f x).1) (.const 0))
    else none
  | _ => none

theorem chainL_chainOf (f : Fn2) : ∀ L : List SymTerm, chainL f (chainOf f L (.const 0)) = (L, .const 0)
  | [] => rfl
  | s :: L => by simp [chainOf, chainL, chainL_chainOf f L]

theorem chainOf_chainL (f : Fn2) : ∀ x : SymTerm, chainOf f (chainL f x).1 (chainL f x).2 = x
  | .app2 g s r => by
    by_cases h : g = f
    · subst h; simp [chainL, chainOf, chainOf_chainL g r]
    · simp [chainL, h, chainOf]
  | .const _ => rfl
  | .var _ => rfl
  | .unknown => rfl
  | .app1 _ _ => rfl
  | .app3 _ _ _ _ => rfl

/-- The summand the next add brings: the next of the trip in progress, or the first of a new trip. -/
def nextL (L : List SymTerm) : Option SymTerm :=
  if topK L < 4 then (((L.drop (topK L)).take 4).map (rn (ρL 256)))[3 - topK L]?
  else ((L.take 4).map (rn (ρL 256)))[3]?

/-- The registers that hold accumulator chains (all 32-bit), from the trace at trip 2. -/
def accIdx : List Nat :=
  [632, 633, 634, 636, 637, 638, 640, 641, 642, 644, 645, 646, 648, 649, 650, 652, 653, 654, 656, 657, 658,
   660, 661, 662, 240, 241, 242, 248, 249, 250, 256, 257, 258, 264, 265, 266, 272, 273, 274, 280, 281, 282,
   288, 289, 290, 296, 297, 298, 328, 329, 330, 336, 337, 338, 344, 345, 346, 352, 353, 354, 360, 361, 362,
   368, 369, 370, 376, 377, 378, 384, 385, 386, 416, 417, 418, 424, 425, 426, 432, 433, 434, 440, 441, 442,
   448, 449, 450, 456, 457, 458, 464, 465, 466, 472, 473, 474]


theorem map_rn_rn (G : List SymTerm) (a b : Nat) :
    (G.map (rn (ρL (256 * a)))).map (rn (ρL (256 * b))) = G.map (rn (ρL (256 * (a + b)))) := by
  rw [List.map_map]; congr 1; funext x
  simp only [Function.comp, rn_comp, ρL_add (show 256 * a % 16 = 0 by omega)]
  congr 2; ring

theorem preB_shift (G : List SymTerm) : ∀ n,
    preB (G.map (rn (ρL 256))) n ++ G.map (rn (ρL 256)) = G.map (rn (ρL (256 * (n + 1)))) ++ preB G n
  | 0 => by simp [preB]
  | n + 1 => by
    have ih := preB_shift G n
    have e := map_rn_rn G 1 (n + 1)
    rw [Nat.mul_one, show 1 + (n + 1) = n + 1 + 1 by omega] at e
    simp only [preB]
    rw [List.append_assoc, ih, e]

theorem preB_add (G : List SymTerm) (c : Nat) : ∀ n,
    preB (G.map (rn (ρL (256 * c)))) n ++ preB G c = preB G (n + c)
  | 0 => by simp [preB]
  | n + 1 => by
    have ih := preB_add G c n
    have e := map_rn_rn G c (n + 1)
    rw [show c + (n + 1) = n + c + 1 by omega] at e
    rw [show n + 1 + c = (n + c) + 1 by omega]
    simp only [preB]
    rw [List.append_assoc, ih, e]

theorem length_preB (G : List SymTerm) : ∀ n, (preB G n).length = n * G.length
  | 0 => by simp [preB]
  | n + 1 => by simp [preB, length_preB G n]; ring

theorem shape_of {L : List SymTerm} (h : accShapeB L = true) :
    topK L + 4 ≤ L.length ∧ L.take (topK L) = (((L.drop (topK L)).take 4).map (rn (ρL 256))).drop (4 - topK L) := by
  simp only [accShapeB, Bool.and_eq_true, decide_eq_true_eq, listEqB_iff] at h
  exact h

theorem topK_le (L : List SymTerm) : 1 ≤ topK L ∧ topK L ≤ 4 := by unfold topK; omega

/-- A step inside a trip. -/
theorem accExtL_step_mid {L : List SymTerm} {T : SymTerm} (hs : accShapeB L = true) (hk : topK L < 4)
    (hT : nextL L = some T) (m : Nat) :
    accShapeB (T :: L) = true ∧ accExtL m (T :: L) = rn (ρL (768 * m)) T :: accExtL m L := by
  obtain ⟨hl, he⟩ := shape_of hs
  have hk1 : topK (T :: L) = topK L + 1 := by
    unfold topK at hk ⊢; simp only [List.length_cons]; omega
  have hG : (((L.drop (topK L)).take 4).map (rn (ρL 256))).length = 4 := by
    simp only [List.length_map, List.length_take, List.length_drop]; omega
  unfold nextL at hT
  rw [if_pos hk] at hT
  have hT' := List.getElem?_eq_some_iff.mp hT
  obtain ⟨hlt, hT'⟩ := hT'
  have hdrop : (((L.drop (topK L)).take 4).map (rn (ρL 256))).drop (4 - (topK L + 1)) =
      T :: (((L.drop (topK L)).take 4).map (rn (ρL 256))).drop (4 - topK L) := by
    rw [show 4 - (topK L + 1) = 3 - topK L by omega, List.drop_eq_getElem_cons (by omega), hT',
      show 3 - topK L + 1 = 4 - topK L by omega]
  constructor
  · simp only [accShapeB, hk1, Bool.and_eq_true, decide_eq_true_eq, listEqB_iff, List.length_cons,
      List.take_succ_cons, List.drop_succ_cons]
    exact ⟨by omega, by rw [hdrop, he]⟩
  · simp only [accExtL, hk1, List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.cons_append]

/-- The step that starts a trip. -/
theorem accExtL_step_new {L : List SymTerm} {T : SymTerm} (hs : accShapeB L = true) (hk : topK L = 4)
    (hT : nextL L = some T) (m : Nat) :
    accShapeB (T :: L) = true ∧ accExtL m (T :: L) = rn (ρL (768 * m)) T :: accExtL m L := by
  obtain ⟨hl, he⟩ := shape_of hs
  rw [hk] at hl he
  simp only [Nat.sub_self, List.drop_zero] at he
  have hk1 : topK (T :: L) = 1 := by
    unfold topK at hk ⊢; simp only [List.length_cons]; omega
  unfold nextL at hT
  rw [if_neg (by omega)] at hT
  have hG : ((L.take 4).map (rn (ρL 256))).length = 4 := by simp; omega
  have hT' := List.getElem?_eq_some_iff.mp hT
  obtain ⟨hlt, hT'⟩ := hT'
  constructor
  · simp only [accShapeB, hk1, Bool.and_eq_true, decide_eq_true_eq, listEqB_iff, List.length_cons,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    refine ⟨by omega, ?_⟩
    rw [show 4 - 1 = 3 from rfl, List.drop_eq_getElem_cons (by omega), hT']
    simp [List.drop_eq_nil_of_le (show ((L.take 4).map (rn (ρL 256))).length ≤ 3 + 1 by omega)]
  · simp only [accExtL, hk1, hk, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.map_cons, List.map_nil, List.singleton_append, List.cons_append, List.cons.injEq, true_and]
    -- L = G1 ++ R with G1 the renamed whole trip below
    set G2 := (L.drop 4).take 4 with hG2
    have hL : L = L.take 4 ++ L.drop 4 := (List.take_append_drop 4 L).symm
    rw [he] at hL ⊢
    simp only [List.nil_append, List.append_assoc]
    conv_lhs => rw [hL]
    rw [← List.append_assoc, preB_shift G2 (3 * m), List.append_assoc]
    congr 1
    rw [List.map_map]; congr 1; funext x
    simp only [Function.comp, rn_comp, ρL_add (show 256 % 16 = 0 by omega)]
    congr 2; omega

theorem map_rn_d (G : List SymTerm) (a b : Nat) (hb : b % 16 = 0) :
    (G.map (rn (ρL b))).map (rn (ρL a)) = G.map (rn (ρL (a + b))) := by
  rw [List.map_map]; congr 1; funext x
  simp only [Function.comp, rn_comp, ρL_add hb]

/-- Three trips on, then `m` multiples more: `m + 1` multiples. -/
theorem accExtL_comp {L : List SymTerm} (hs : accShapeB L = true) (m : Nat) :
    accShapeB (accExtL 1 L) = true ∧ accExtL m (accExtL 1 L) = accExtL (m + 1) L := by
  obtain ⟨hl, he⟩ := shape_of hs
  obtain ⟨k1, k4⟩ := topK_le L
  set k := topK L with hk
  set G2 := (L.drop k).take 4 with hG2
  have hG2l : G2.length = 4 := by simp [hG2]; omega
  have hG1l : ((L.take k).map (rn (ρL (768 * 1)))).length = k := by simp; omega
  have hpre : preB G2 3 = G2.map (rn (ρL 768)) ++ preB G2 2 := rfl
  have hL1 : accExtL 1 L = (L.take k).map (rn (ρL (768 * 1))) ++ (preB G2 (3 * 1) ++ L.drop k) := by
    simp only [accExtL, ← hk, ← hG2, List.append_assoc]
  have hlen : (accExtL 1 L).length = L.length + 12 := by
    rw [hL1]; simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
      length_preB, hG2l]; omega
  have hk' : topK (accExtL 1 L) = k := by
    unfold topK at hk ⊢; rw [hlen]; omega
  have htake : (accExtL 1 L).take k = (L.take k).map (rn (ρL 768)) := by
    rw [hL1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (accExtL 1 L).drop k = preB G2 3 ++ L.drop k := by
    rw [hL1, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have hG2' : ((accExtL 1 L).drop k).take 4 = G2.map (rn (ρL 768)) := by
    rw [hdrop, hpre, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega)]
  constructor
  · simp only [accShapeB, hk', Bool.and_eq_true, decide_eq_true_eq, listEqB_iff, hlen]
    refine ⟨by omega, ?_⟩
    rw [htake, hG2', he, List.map_drop, map_rn_d _ 768 256 (by norm_num), map_rn_d _ 256 768 (by norm_num)]
  · rw [accExtL, hk', htake, hG2', hdrop, map_rn_d _ _ _ (by norm_num),
      show 768 * m + 768 = 768 * (m + 1) by ring]
    conv_rhs => unfold accExtL
    have hP : preB (G2.map (rn (ρL 768))) (3 * m) ++ preB G2 3 = preB G2 (3 * (m + 1)) := by
      rw [show (768 : Nat) = 256 * 3 from rfl, preB_add G2 3 (3 * m), show 3 * m + 3 = 3 * (m + 1) by ring]
    rw [← hk, ← hG2, ← List.append_assoc, List.append_assoc _ (preB (G2.map (rn (ρL 768))) (3 * m)), hP]

theorem chainL_app2_self (f : Fn2) (T x : SymTerm) :
    chainL f (.app2 f T x) = (T :: (chainL f x).1, (chainL f x).2) := by
  simp [chainL]

theorem accExt_app2 (m : Nat) (f : Fn2) (p q : SymTerm) :
    accExt m (.app2 f p q) =
      if accShapeB (chainL f (.app2 f p q)).1 && symTermEq (chainL f (.app2 f p q)).2 (.const 0) then
        some (chainOf f (accExtL m (chainL f (.app2 f p q)).1) (.const 0)) else none := rfl

theorem accExt_some {m : Nat} {f : Fn2} {p q y : SymTerm} (h : accExt m (.app2 f p q) = some y) :
    accShapeB (chainL f (.app2 f p q)).1 = true ∧ (chainL f (.app2 f p q)).2 = .const 0 ∧
      y = chainOf f (accExtL m (chainL f (.app2 f p q)).1) (.const 0) := by
  rw [accExt_app2] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, symTermEq_iff] at hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2, h.symm⟩

theorem accExtL_ne_nil {m : Nat} {L : List SymTerm} (hs : accShapeB L = true) : accExtL m L ≠ [] := by
  obtain ⟨hl, -⟩ := shape_of hs
  obtain ⟨k1, -⟩ := topK_le L
  unfold accExtL
  intro h
  have := congrArg List.length h
  simp only [List.length_append, List.length_map, List.length_take, List.length_nil] at this
  omega

/-- The extended chain is a chain of the same add. -/
theorem accExt_head {m : Nat} {f : Fn2} {p q y : SymTerm} (h : accExt m (.app2 f p q) = some y) :
    ∃ p' q', y = .app2 f p' q' := by
  obtain ⟨hs, -, rfl⟩ := accExt_some h
  cases hL : accExtL m (chainL f (.app2 f p q)).1 with
  | nil => exact absurd hL (accExtL_ne_nil hs)
  | cons s L => exact ⟨s, chainOf f L (.const 0), rfl⟩

/-- An accumulate step: the next summand added on the left, its image three trips on added on the right. -/
theorem accExt_step {m : Nat} {f : Fn2} {p q y T : SymTerm} (h : accExt m (.app2 f p q) = some y)
    (hT : nextL (chainL f (.app2 f p q)).1 = some T) :
    accExt m (.app2 f T (.app2 f p q)) = some (.app2 f (rn (ρL (768 * m)) T) y) := by
  obtain ⟨hs, hb, rfl⟩ := accExt_some h
  have hst : accShapeB (T :: (chainL f (.app2 f p q)).1) = true ∧
      accExtL m (T :: (chainL f (.app2 f p q)).1) = rn (ρL (768 * m)) T :: accExtL m (chainL f (.app2 f p q)).1 := by
    obtain ⟨-, k4⟩ := topK_le (chainL f (.app2 f p q)).1
    rcases Nat.lt_or_ge (topK (chainL f (.app2 f p q)).1) 4 with hk | hk
    · exact accExtL_step_mid hs hk hT m
    · exact accExtL_step_new hs (by omega) hT m
  rw [accExt_app2, chainL_app2_self, if_pos (by simp only [hst.1, hb, Bool.true_and]; rfl), hst.2]
  rfl

/-- One multiple, then `m` more. -/
theorem accExt_comp {m : Nat} {f : Fn2} {p q y z : SymTerm} (h1 : accExt 1 (.app2 f p q) = some y)
    (h2 : accExt m y = some z) : accExt (m + 1) (.app2 f p q) = some z := by
  obtain ⟨p', q', hy⟩ := accExt_head h1
  obtain ⟨hs, hb, hy1⟩ := accExt_some h1
  obtain ⟨hs2, hm⟩ := accExtL_comp hs m
  rw [hy] at h2
  obtain ⟨-, -, hz⟩ := accExt_some h2
  rw [← hy, hy1, chainL_chainOf] at hz
  rw [hm] at hz
  subst hz
  rw [accExt_app2, if_pos (by simp only [hs, hb, Bool.true_and]; rfl)]

/-! ## Chains the other way round

A quarter of the accumulators add the old chain on the left: `((0 + s_n) + …) + s₁`, newest summand
outermost on the right. The same lists describe them. -/

/-- The summands of a left-nested chain of `f`, newest first, and what is below them. -/
def chainR (f : Fn2) : SymTerm → List SymTerm × SymTerm
  | .app2 g r s => if g == f then ((s :: (chainR f r).1), (chainR f r).2) else ([], .app2 g r s)
  | x => ([], x)

/-- The left-nested chain of `f` with summands `L` (newest first) on `b`. -/
def chainOfR (f : Fn2) : List SymTerm → SymTerm → SymTerm
  | [], b => b
  | s :: L, b => .app2 f (chainOfR f L b) s

/-- A left-nested accumulator three trips on, `m` times. -/
def accExtM (m : Nat) (x : SymTerm) : Option SymTerm :=
  match x with
  | .app2 f _ _ =>
    if accShapeB (chainR f x).1 && symTermEq (chainR f x).2 (.const 0) then
      some (chainOfR f (accExtL m (chainR f x).1) (.const 0))
    else none
  | _ => none

theorem chainR_chainOfR (f : Fn2) : ∀ L : List SymTerm, chainR f (chainOfR f L (.const 0)) = (L, .const 0)
  | [] => rfl
  | s :: L => by simp [chainOfR, chainR, chainR_chainOfR f L]

theorem chainR_app2_self (f : Fn2) (x T : SymTerm) :
    chainR f (.app2 f x T) = (T :: (chainR f x).1, (chainR f x).2) := by
  simp [chainR]

theorem accExtM_app2 (m : Nat) (f : Fn2) (p q : SymTerm) :
    accExtM m (.app2 f p q) =
      if accShapeB (chainR f (.app2 f p q)).1 && symTermEq (chainR f (.app2 f p q)).2 (.const 0) then
        some (chainOfR f (accExtL m (chainR f (.app2 f p q)).1) (.const 0)) else none := rfl

theorem accExtM_some {m : Nat} {f : Fn2} {p q y : SymTerm} (h : accExtM m (.app2 f p q) = some y) :
    accShapeB (chainR f (.app2 f p q)).1 = true ∧ (chainR f (.app2 f p q)).2 = .const 0 ∧
      y = chainOfR f (accExtL m (chainR f (.app2 f p q)).1) (.const 0) := by
  rw [accExtM_app2] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, symTermEq_iff] at hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2, h.symm⟩

theorem accExtM_head {m : Nat} {f : Fn2} {p q y : SymTerm} (h : accExtM m (.app2 f p q) = some y) :
    ∃ p' q', y = .app2 f p' q' := by
  obtain ⟨hs, -, rfl⟩ := accExtM_some h
  cases hL : accExtL m (chainR f (.app2 f p q)).1 with
  | nil => exact absurd hL (accExtL_ne_nil hs)
  | cons s L => exact ⟨chainOfR f L (.const 0), s, rfl⟩

/-- A left-nested accumulate step: the old chain on the left, the next summand on the right. -/
theorem accExtM_step {m : Nat} {f : Fn2} {p q y T : SymTerm} (h : accExtM m (.app2 f p q) = some y)
    (hT : nextL (chainR f (.app2 f p q)).1 = some T) :
    accExtM m (.app2 f (.app2 f p q) T) = some (.app2 f y (rn (ρL (768 * m)) T)) := by
  obtain ⟨hs, hb, rfl⟩ := accExtM_some h
  have hst : accShapeB (T :: (chainR f (.app2 f p q)).1) = true ∧
      accExtL m (T :: (chainR f (.app2 f p q)).1) = rn (ρL (768 * m)) T :: accExtL m (chainR f (.app2 f p q)).1 := by
    obtain ⟨-, k4⟩ := topK_le (chainR f (.app2 f p q)).1
    rcases Nat.lt_or_ge (topK (chainR f (.app2 f p q)).1) 4 with hk | hk
    · exact accExtL_step_mid hs hk hT m
    · exact accExtL_step_new hs (by omega) hT m
  rw [accExtM_app2, chainR_app2_self, if_pos (by simp only [hst.1, hb, Bool.true_and]; rfl), hst.2]
  rfl

theorem accExtM_comp {m : Nat} {f : Fn2} {p q y z : SymTerm} (h1 : accExtM 1 (.app2 f p q) = some y)
    (h2 : accExtM m y = some z) : accExtM (m + 1) (.app2 f p q) = some z := by
  obtain ⟨p', q', hy⟩ := accExtM_head h1
  obtain ⟨hs, hb, hy1⟩ := accExtM_some h1
  obtain ⟨hs2, hm⟩ := accExtL_comp hs m
  rw [hy] at h2
  obtain ⟨-, -, hz⟩ := accExtM_some h2
  rw [← hy, hy1, chainR_chainOfR] at hz
  rw [hm] at hz
  subst hz
  rw [accExtM_app2, if_pos (by simp only [hs, hb, Bool.true_and]; rfl)]

/-- The left-nested chain registers. -/
def accIdxM : List Nat :=
  [663, 659, 655, 651, 647, 643, 639, 635, 239, 247, 255, 263, 271, 279, 287, 295,
   327, 335, 343, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 455, 463, 471]

/-- A chain extended, left-nested when `b`. -/
def accExtB (b : Bool) (m : Nat) (x : SymTerm) : Option SymTerm := if b then accExtM m x else accExt m x

/-- Which way the chain in register `i` is nested. -/
def mirB (i : Nat) : Bool := accIdxM.contains i

theorem accExtB_head {b : Bool} {m : Nat} {f : Fn2} {p q y : SymTerm} (h : accExtB b m (.app2 f p q) = some y) :
    ∃ p' q', y = .app2 f p' q' := by
  cases b
  · exact accExt_head h
  · exact accExtM_head h

theorem accExtB_comp {b : Bool} {m : Nat} {f : Fn2} {p q y z : SymTerm} (h1 : accExtB b 1 (.app2 f p q) = some y)
    (h2 : accExtB b m y = some z) : accExtB b (m + 1) (.app2 f p q) = some z := by
  cases b
  · exact accExt_comp h1 h2
  · exact accExtM_comp h1 h2

set_option maxRecDepth 20000 in
theorem accIdx_ne : ∀ i ∈ accIdx ++ accIdxM, i ≠ 668 ∧ i ≠ 631 ∧ i ≠ 630 := by decide

/-- An accumulator-chain register, nested either way. -/
def accKeyB (k : RegKey) : Bool := k.1 == 3 && (accIdx.contains k.2 || accIdxM.contains k.2)

/-- A chain register is none of the other kinds. -/
theorem accKey_other {k : RegKey} (h : accKeyB k = true) :
    k ≠ (3, 668) ∧ k ≠ (3, 631) ∧ k ≠ (4, 60) ∧ addrKey k = false ∧ ktKey k = false := by
  obtain ⟨k1, k2⟩ := k
  simp only [accKeyB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨rfl, hm⟩ := h
  obtain ⟨n1, n2, n3⟩ := accIdx_ne k2 (List.mem_append.mpr hm)
  refine ⟨by simp [n1], by simp [n2], by simp, by simp [addrKey], ?_⟩
  simp [ktKey, n3]

/-- The 64-bit registers the epilogue packs accumulator pairs into. -/
def packKeyB (k : RegKey) : Bool := k.1 == 4 && 89 ≤ k.2 && k.2 ≤ 104

/-- A packed pair of chains, each extended `m` times (the first left-nested when `b`); a constant
(before the epilogue) stays. -/
def valExt (b : Bool) (m : Nat) (x : SymTerm) : Option SymTerm :=
  match x with
  | .const z => some (.const z)
  | .app2 (.pack q) X1 X2 =>
    if IsAcc X1 && IsAcc X2 then
      match accExtB b m X1, accExt m X2 with
      | some Y1, some Y2 => some (.app2 (.pack q) Y1 Y2)
      | _, _ => none
    else none
  | _ => none

theorem isAcc_extB {b : Bool} {m : Nat} {x y : SymTerm} (hx : IsAcc x = true) (h : accExtB b m x = some y) :
    IsAcc y = true := by
  obtain ⟨f, p, q, rfl⟩ : ∃ f p q, x = .app2 f p q := by
    cases x <;> simp [IsAcc] at hx; exact ⟨_, _, _, rfl⟩
  obtain ⟨p', q', rfl⟩ := accExtB_head h
  cases f <;> simp_all [IsAcc]

theorem isAcc_ext {m : Nat} {x y : SymTerm} (hx : IsAcc x = true) (h : accExt m x = some y) : IsAcc y = true :=
  isAcc_extB (b := false) hx h

theorem accExtB_comp' {b : Bool} {m : Nat} {x y z : SymTerm} (hx : IsAcc x = true) (h1 : accExtB b 1 x = some y)
    (h2 : accExtB b m y = some z) : accExtB b (m + 1) x = some z := by
  obtain ⟨f, p, q, rfl⟩ : ∃ f p q, x = .app2 f p q := by
    cases x <;> simp [IsAcc] at hx; exact ⟨_, _, _, rfl⟩
  exact accExtB_comp h1 h2

theorem accExt_comp' {m : Nat} {x y z : SymTerm} (hx : IsAcc x = true) (h1 : accExt 1 x = some y)
    (h2 : accExt m y = some z) : accExt (m + 1) x = some z :=
  accExtB_comp' (b := false) hx h1 h2

theorem valExt_comp {b : Bool} {m : Nat} {x y z : SymTerm} (h1 : valExt b 1 x = some y)
    (h2 : valExt b m y = some z) : valExt b (m + 1) x = some z := by
  unfold valExt at h1
  split at h1
  · simp only [Option.some.injEq] at h1; subst h1
    simpa [valExt] using h2
  · rename_i q X1 X2
    split_ifs at h1 with hc
    simp only [Bool.and_eq_true] at hc
    split at h1
    · rename_i Y1 Y2 e1 e2
      simp only [Option.some.injEq] at h1; subst h1
      unfold valExt at h2
      have hy : IsAcc Y1 && IsAcc Y2 := by simp [isAcc_extB hc.1 e1, isAcc_ext hc.2 e2]
      simp only [hy, if_true] at h2
      split at h2
      · rename_i Z1 Z2 f1 f2
        simp only [Option.some.injEq] at h2; subst h2
        simp only [valExt, hc.1, hc.2, Bool.and_self, if_true, accExtB_comp' hc.1 e1 f1, accExt_comp' hc.2 e2 f2]
      · cases h2
    · cases h1
  · cases h1

end Sol.TcAnyM
