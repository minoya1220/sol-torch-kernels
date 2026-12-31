import Sol.Red128Tree
import Sol.Fill

/-!
# Merge trees of reductions whose lanes carry several values

A lane's state is `n` values. A `Merge` gives the kernel's steps as templates (`Sol.fill`) over the states they
combine: the update by one element, the merges of the four accumulators, and the butterflies before and after the
barrier. `Merge.lastArgs m r` are the `2 n` values that team `r`'s last butterfly combines, as terms over the
input cells alone.

`Kernel.fillShape` checks the kernel's named terms against the templates one butterfly at a time, and
`Kernel.fillLanes` checks each lane's state before the first butterfly. `args_eval` is what they imply.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3)
open Sol.AddConc (teq eq_of_teq)

namespace Sol.Red128

/-- A state `a` and a state `b` in a template's holes. -/
def two (n : Nat) (a b : Nat → SymTerm) (i : Nat) : SymTerm :=
  if i < n then a i else if i < n + n then b (i - n) else .unknown

/-- The steps of a reduction with `n` values per lane: value `k` of each step's result is template `k`. -/
structure Merge where
  n : Nat
  /-- An accumulator's start. -/
  init : Nat → SymTerm := fun _ => .const 0
  /-- One element (hole `n`) into a state. -/
  updT : Nat → SymTerm
  /-- Accumulators 0 and 2, and 1 and 3; then the two results. -/
  mrg1 : Nat → SymTerm
  mrg2 : Nat → SymTerm
  /-- The first butterfly, the other four, and the first one after the barrier. -/
  bfly0 : Nat → SymTerm
  bfly : Nat → SymTerm
  post : Nat → SymTerm

namespace Merge
variable (m : Merge)

def ap (tpl : Nat → SymTerm) (a b : Nat → SymTerm) (k : Nat) : SymTerm := Sol.fill (two m.n a b) (tpl k)

def upd (s : Nat → SymTerm) (x : SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < m.n then s i else if i = m.n then x else .unknown) (m.updT k)

/-- Lane `j`'s state after its loop and the merge of its four accumulators. -/
def specP (j : Nat) : Nat → SymTerm :=
  let acc (k : Nat) := m.upd (m.upd m.init (Kernel.xel (j / 128) (4 * (j % 128) + k)))
    (Kernel.xel (j / 128) (512 + 4 * (j % 128) + k))
  m.ap m.mrg2 (m.ap m.mrg1 (acc 0) (acc 2)) (m.ap m.mrg1 (acc 1) (acc 3))

/-- The template of butterfly `s` before the barrier. -/
def cT (s : Nat) : Nat → SymTerm := if s = 0 then m.bfly0 else m.bfly

/-- Lane `j`'s state after `s` butterflies. -/
def TT : Nat → Nat → Nat → SymTerm
  | 0, j, k => m.specP j k
  | s + 1, j, k => m.ap (m.cT s) (TT s j) (TT s (Kernel.bflySrc (2 ^ s) j)) k

/-- After the barrier and the first butterfly. -/
def UU1 (j : Nat) (k : Nat) : SymTerm :=
  m.ap m.post (m.TT 5 (Kernel.ldSrc j)) (m.TT 5 (Kernel.ldSrc (Kernel.bflySrc 1 j))) k

/-- The last butterfly's inputs: lanes `128 r` and `128 r + 2`. -/
def lastArgs (r : Nat) : Nat → SymTerm := two m.n (m.UU1 (128 * r)) (m.UU1 (128 * r + 2))

/-- The templates read only their holes, and the start reads nothing. -/
def closed : Bool :=
  ((List.range m.n).all fun k => Sol.closedT0 (m.init k)) && [m.updT, m.mrg1, m.mrg2, m.bfly0, m.bfly, m.post].all fun t => (List.range m.n).all fun k => Sol.closedT (t k)

end Merge

/-! ## Every term of the tree is over the input cells alone -/

section closed
variable {m : Merge}

theorem allN {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {k : Nat} (hk : k < n) : p k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem Merge.closedAt (h : m.closed = true) {t : Nat → SymTerm}
    (ht : t ∈ [m.updT, m.mrg1, m.mrg2, m.bfly0, m.bfly, m.post]) {k : Nat} (hk : k < m.n) :
    Sol.closedT (t k) = true := 
  allN (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht) hk

theorem Merge.cT_mem (s : Nat) : m.cT s ∈ [m.updT, m.mrg1, m.mrg2, m.bfly0, m.bfly, m.post] := by
  unfold Merge.cT; split <;> simp

theorem ap_closed {tpl : SymTerm} (ht : Sol.closedT tpl = true) {n : Nat} {a b : Nat → SymTerm}
    (ha : ∀ i < n, Sol.closedT0 (a i) = true) (hb : ∀ i < n, Sol.closedT0 (b i) = true) :
    Sol.closedT0 (Sol.fill (two n a b) tpl) = true :=
  Sol.fill_closed (fun i => by
    unfold two; split
    · exact ha i ‹_›
    · split
      · exact hb _ (by omega)
      · rfl) _ ht

theorem Merge.specP_closed (h : m.closed = true) (j : Nat) {k : Nat} (hk : k < m.n) :
    Sol.closedT0 (m.specP j k) = true := by
  have hupd : ∀ {s x}, (∀ i < m.n, Sol.closedT0 (s i) = true) → Sol.closedT0 x = true →
      ∀ i < m.n, Sol.closedT0 (m.upd s x i) = true := fun hs hx i hi =>
    Sol.fill_closed (fun i => by
      split
      · exact hs i ‹_›
      · split
        · exact hx
        · rfl) _ (m.closedAt h (by simp) hi)
  have hx : ∀ r c, Sol.closedT0 (Kernel.xel r c) = true := fun r c => by unfold Kernel.xel; split <;> rfl
  have hacc : ∀ a b, ∀ i < m.n, Sol.closedT0 (m.upd (m.upd m.init (Kernel.xel (j / 128) a))
      (Kernel.xel (j / 128) b) i) = true := fun a b => 
    hupd (hupd (fun _ hi => allN (Bool.and_eq_true_iff.mp h).1 hi) (hx _ a)) (hx _ b)
  exact ap_closed (m.closedAt h (by simp) hk)
    (fun i hi => ap_closed (m.closedAt h (by simp) hi) (hacc _ _) (hacc _ _))
    (fun i hi => ap_closed (m.closedAt h (by simp) hi) (hacc _ _) (hacc _ _))

end closed

/-! ## The kernel's terms, checked against the templates -/

/-- Where the kernel exchanges its values: value `k` of butterfly `s` at shuffle `bf s + k`, the shared stores and
loads, and the shuffles of the two butterflies after the barrier. -/
structure Sites where
  bf : Nat → Nat
  st : Nat
  ld : Nat
  u0 : Nat
  u1 : Nat

namespace Kernel
variable (K : Kernel) (m : Merge) (w : Sites)

/-- The term stored in shared memory at site `x`. -/
def stored (x : Nat) : SymTerm := match findOwn (.warpValue x 3 0) K.stgs with | some (_, T) => T | none => .unknown

/-- The kernel's state after `s` butterflies (`s = 5`: the stored state). -/
def Tk (s k : Nat) : SymTerm := if s < 5 then K.sent (w.bf s + k) else K.stored (w.st + k)

def vars (x : Nat) (i : Nat) : SymTerm := .var (.warpValue (x + i) 0 0)

def ldVar (k : Nat) : SymTerm := .var (.warpValue (w.ld + k) 2 0)

/-- The kernel's last butterfly's inputs. -/
def kArgs : Nat → SymTerm := two m.n (fun k => K.sent (w.u1 + k)) (vars w.u1)

def fillShape : Bool :=
  m.closed && ((List.range 5).all fun s => (List.range m.n).all fun k =>
    teq (K.Tk w (s + 1) k) (m.ap (m.cT s) (K.Tk w s) (vars (w.bf s)) k) &&
    K.pulls (.warpValue (w.bf s + k) 0 0) (K.Tk w s k) (bflySrc (2 ^ s))) &&
  ((List.range m.n).all fun k =>
    K.pulls (.warpValue (w.ld + k) 2 0) (K.Tk w 5 k) ldSrc &&
    teq (K.sent (w.u1 + k)) (m.ap m.post (ldVar w) (vars w.u0) k) &&
    K.pulls (.warpValue (w.u0 + k) 0 0) (ldVar w k) (bflySrc 1) &&
    K.pulls (.warpValue (w.u1 + k) 0 0) (K.sent (w.u1 + k)) (bflySrc 2))

def fillLanes : Bool := (List.range 256).all fun j => (List.range m.n).all fun k =>
  teq (foldC3 (K.ceT j) (K.sent (w.bf 0 + k))) (m.specP j k)

/-! ## Evaluation -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {K m w}

omit [IsStrictOrderedRing 𝕜] in
theorem two_eval {e₁ e₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {n : Nat} {a b a' b' : Nat → SymTerm}
    (ha : ∀ i < n, (a i).evalVal e₁ M₀ = (a' i).evalVal e₂ M₀)
    (hb : ∀ i < n, (b i).evalVal e₁ M₀ = (b' i).evalVal e₂ M₀) (i : Nat) :
    (two n a b i).evalVal e₁ M₀ = (two n a' b' i).evalVal e₂ M₀ := by
  unfold two; split
  · exact ha i ‹_›
  · split
    · exact hb _ (by omega)
    · simp only [SymTerm.evalVal]

theorem bfly_lt {k t : Nat} (hk : k < 32) (ht : t < 256) : bflySrc k t < 256 := by
  unfold bflySrc
  have : t % 32 ^^^ k < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
  omega

theorem pulls_at (hK : K.Ok) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {v : Var} {T : SymTerm}
    {src : Nat → Nat} (h : K.pulls v T src = true) (j : Fin K.E.ntid) (hj : src j.val < 256) :
    K.envR2 L M₀ c j v = T.evalVal (K.envR2 L M₀ c (lane (src j.val) hj)) M₀ := by
  rw [pulls_eval hK M₀ c h, show srcFin src j = lane (src j.val) hj from srcFin_lane j.isLt hj rfl]

section
variable (hK : K.Ok) (hs : K.fillShape m w = true) (hl : K.fillLanes m w = true)
include hK hs hl

theorem Tk_eval {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ (j : Fin K.E.ntid) k, k < m.n →
      (K.Tk w s k).evalVal (K.envR2 L M₀ c j) M₀ = (m.TT s j.val k).evalVal (fun _ => none) M₀
  | 0, _, j, k, hk => by
    have hc := hs
    simp only [fillShape, Bool.and_eq_true] at hc
    show (K.sent (w.bf 0 + k)).evalVal _ M₀ = _
    rw [← Sol.RowSum.foldC3_eval (ceT_sound2 hK.steps.1 hK.steps.2.1 hK.steps.2.2.1 hF M₀ c j),
      eq_of_teq (allN (all256 hl j) hk)]
    exact Sol.closed_env M₀ _ (m.specP_closed hc.1.1 _ hk)
  | s + 1, hn, j, k, hk => by
    have ih := Tk_eval hF M₀ c s (by omega)
    have hc := hs
    simp only [fillShape, Bool.and_eq_true] at hc
    have hx := allN hc.1.2 hn
    have hx' := allN hx hk
    simp only [Bool.and_eq_true] at hx'
    rw [eq_of_teq hx'.1]
    refine Sol.fill_congr M₀ (two_eval (ih j) fun i hi => ?_) _ (m.closedAt hc.1.1 (m.cT_mem s) hk)
    have hp := allN hx hi
    simp only [Bool.and_eq_true] at hp
    have hlt : bflySrc (2 ^ s) j.val < 256 :=
      bfly_lt (by have h5 : s < 5 := hn; clear * - h5; interval_cases s <;> decide) (lt256 j)
    exact (pulls_at hK M₀ c hp.2 j hlt).trans (ih _ i hi)

theorem sent_eval {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (j : Fin K.E.ntid) {k : Nat} (hk : k < m.n) :
    (K.sent (w.u1 + k)).evalVal (K.envR2 L M₀ c j) M₀ = (m.UU1 j.val k).evalVal (fun _ => none) M₀ := by
  have hc := hs
  simp only [fillShape, Bool.and_eq_true] at hc
  have hx : ∀ i < m.n, _ := fun i hi => allN hc.2 hi
  simp only [Bool.and_eq_true] at hx
  have hld : ∀ (j : Fin K.E.ntid) i, i < m.n →
      (ldVar w i).evalVal (K.envR2 L M₀ c j) M₀ = (m.TT 5 (ldSrc j.val) i).evalVal (fun _ => none) M₀ :=
    fun j i hi => (pulls_at hK M₀ c (hx i hi).1.1.1 j (by have := lt256 j; unfold ldSrc; omega)).trans
      (Tk_eval hK hs hl hF M₀ c 5 le_rfl _ i hi)
  rw [eq_of_teq (hx k hk).1.1.2]
  refine Sol.fill_congr M₀ (two_eval (hld j) fun i hi => ?_) _ (m.closedAt hc.1.1 (by simp) hk)
  exact (pulls_at hK M₀ c (hx i hi).1.2 j (bfly_lt (by omega) (lt256 j))).trans (hld _ i hi)

/-- The last butterfly's inputs on lane `128 r` have the values of `m.lastArgs r`, so a closed template of them does. -/
theorem args_eval {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {r : Nat} (hr : r < 2)
    {t : SymTerm} (ht : Sol.closedT t = true) :
    (Sol.fill (K.kArgs m w) t).evalVal (K.envR2 L M₀ c (lane (128 * r) (by omega))) M₀ =
      (Sol.fill (m.lastArgs r) t).evalVal (fun _ => none) M₀ := by
  have hc := hs
  simp only [fillShape, Bool.and_eq_true] at hc
  have hb : bflySrc 2 (128 * r) = 128 * r + 2 := by rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  refine Sol.fill_congr M₀ (two_eval (fun i hi => sent_eval hK hs hl hF M₀ c _ hi) fun i hi => ?_) _ ht
  have hp := allN hc.2 hi
  simp only [Bool.and_eq_true] at hp
  have h := (pulls_at hK M₀ c hp.2 (lane (128 * r) (by omega)) (by show bflySrc 2 (128 * r) < 256; omega)).trans
    (sent_eval hK hs hl hF M₀ c _ hi)
  simp only [hb] at h
  exact h

end
end Kernel
end Sol.Red128
