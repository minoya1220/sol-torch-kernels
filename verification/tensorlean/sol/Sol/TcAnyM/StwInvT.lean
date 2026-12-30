import Sol.TcAnyM.EnvT
import Sol.Tc.Lit

/-! # The extended store values read no epilogue item

The stored values of `stwExt m (stwOf T0)` are free of environment-dependent functions and read no
epilogue item (`QT`): the recorded values are (`stwQ_ok`), and extending a chain only renames its
summands by multiples of 16 (`extV_QT`). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-- The epilogue's items. -/
def PepT : Var → Bool
  | .warpValue _ p _ => p == 2 || p == 3
  | _ => false

/-- Free of environment-dependent functions, and no epilogue item. -/
def QT (t : SymTerm) : Prop := Sol.WarpEnv.envFreeT t = true ∧ t.mentions PepT = false

theorem mentions_mono {P Q : Var → Bool} (h : ∀ v, P v = true → Q v = true) :
    ∀ t : SymTerm, t.mentions Q = false → t.mentions P = false
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hq => by
    simp only [SymTerm.mentions] at hq ⊢
    cases hp : P v
    · rfl
    · rw [h v hp] at hq; cases hq
  | .app1 _ a, hq => by simp only [SymTerm.mentions] at hq ⊢; exact mentions_mono h a hq
  | .app2 _ a b, hq => by
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨mentions_mono h a hq.1, mentions_mono h b hq.2⟩
  | .app3 _ a b c, hq => by
    simp only [SymTerm.mentions, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨⟨mentions_mono h a hq.1.1, mentions_mono h b hq.1.2⟩, mentions_mono h c hq.2⟩

theorem PepT_ρL {d : Nat} (hd : d % 16 = 0) (v : Var) : PepT (ρL d v) = true → PepT v = true := by
  cases v with
  | warpValue s p mm =>
    simp only [ρL, PepT, Bool.or_eq_true, beq_iff_eq]
    split
    · omega
    · exact id
  | _ => simp [ρL, PepT]

theorem QT_rn {d : Nat} (hd : d % 16 = 0) {t : SymTerm} (h : QT t) : QT (rn (ρL d) t) :=
  ⟨by rw [envFreeT_rn]; exact h.1, by rw [mentions_rn]; exact mentions_mono (PepT_ρL hd) t h.2⟩

theorem QT_app2 {f : Fn2} {a b : SymTerm} :
    QT (.app2 f a b) ↔ Sol.WarpEnv.fn2EnvFree f = true ∧ QT a ∧ QT b := by
  simp only [QT, Sol.WarpEnv.envFreeT, SymTerm.mentions, Bool.and_eq_true, Bool.or_eq_false_iff]
  tauto

theorem chainL_QT (f : Fn2) : ∀ x : SymTerm, QT x → ∀ y ∈ (chainL f x).1, QT y
  | .app2 g s r, h, y, hy => by
    have h' := QT_app2.mp h
    simp only [chainL] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h'.2.1
      · exact chainL_QT f r h'.2.2 y hy
    · simp at hy
  | .const _, _, y, hy => by simp [chainL] at hy
  | .unknown, _, y, hy => by simp [chainL] at hy
  | .var _, _, y, hy => by simp [chainL] at hy
  | .app1 _ _, _, y, hy => by simp [chainL] at hy
  | .app3 _ _ _ _, _, y, hy => by simp [chainL] at hy

theorem chainR_QT (f : Fn2) : ∀ x : SymTerm, QT x → ∀ y ∈ (chainR f x).1, QT y
  | .app2 g r s, h, y, hy => by
    have h' := QT_app2.mp h
    simp only [chainR] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h'.2.2
      · exact chainR_QT f r h'.2.1 y hy
    · simp at hy
  | .const _, _, y, hy => by simp [chainR] at hy
  | .unknown, _, y, hy => by simp [chainR] at hy
  | .var _, _, y, hy => by simp [chainR] at hy
  | .app1 _ _, _, y, hy => by simp [chainR] at hy
  | .app3 _ _ _ _, _, y, hy => by simp [chainR] at hy

theorem QT_const (z : Int) : QT (.const z) := ⟨rfl, rfl⟩

theorem chainOf_QT {f : Fn2} (hf : Sol.WarpEnv.fn2EnvFree f = true) {b : SymTerm} (hb : QT b) :
    ∀ L : List SymTerm, (∀ y ∈ L, QT y) → QT (chainOf f L b)
  | [], _ => hb
  | s :: L, h => QT_app2.mpr ⟨hf, h s (by simp), chainOf_QT hf hb L (fun y hy => h y (by simp [hy]))⟩

theorem chainOfR_QT {f : Fn2} (hf : Sol.WarpEnv.fn2EnvFree f = true) {b : SymTerm} (hb : QT b) :
    ∀ L : List SymTerm, (∀ y ∈ L, QT y) → QT (chainOfR f L b)
  | [], _ => hb
  | s :: L, h => QT_app2.mpr ⟨hf, chainOfR_QT hf hb L (fun y hy => h y (by simp [hy])), h s (by simp)⟩

theorem preB_QT {G : List SymTerm} (hG : ∀ y ∈ G, QT y) : ∀ n, ∀ y ∈ preB G n, QT y
  | 0, y, hy => by simp [preB] at hy
  | n + 1, y, hy => by
    simp only [preB, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · exact QT_rn (by omega) (hG x hx)
    · exact preB_QT hG n y hy

theorem accExtL_QT (m : Nat) {L : List SymTerm} (hL : ∀ y ∈ L, QT y) : ∀ y ∈ accExtL m L, QT y := by
  intro y hy
  simp only [accExtL, List.mem_append, List.mem_map] at hy
  rcases hy with (⟨x, hx, rfl⟩ | hy) | hy
  · exact QT_rn (by omega) (hL x (List.mem_of_mem_take hx))
  · exact preB_QT (fun x hx => hL x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) _ y hy
  · exact hL y (List.mem_of_mem_drop hy)

theorem accExt_QT {m : Nat} {x y : SymTerm} (hx : QT x) (h : accExt m x = some y) : QT y := by
  cases x with
  | app2 f p q =>
    unfold accExt at h
    dsimp only at h
    split at h
    · cases h
      exact chainOf_QT (QT_app2.mp hx).1 (QT_const 0) _ (accExtL_QT m (chainL_QT f _ hx))
    · cases h
  | _ => unfold accExt at h; cases h

theorem accExtM_QT {m : Nat} {x y : SymTerm} (hx : QT x) (h : accExtM m x = some y) : QT y := by
  cases x with
  | app2 f p q =>
    unfold accExtM at h
    dsimp only at h
    split at h
    · cases h
      exact chainOfR_QT (QT_app2.mp hx).1 (QT_const 0) _ (accExtL_QT m (chainR_QT f _ hx))
    · cases h
  | _ => unfold accExtM at h; cases h

theorem valExt_QT {b : Bool} {m : Nat} {x y : SymTerm} (hx : QT x) (h : valExt b m x = some y) : QT y := by
  unfold valExt at h
  split at h
  · cases h; exact QT_const _
  · rename_i q X1 X2
    have hx' := QT_app2.mp hx
    split_ifs at h
    split at h
    · rename_i Y1 Y2 e1 e2
      cases h
      refine QT_app2.mpr ⟨hx'.1, ?_, accExt_QT hx'.2.2 e2⟩
      cases b
      · exact accExt_QT hx'.2.1 e1
      · exact accExtM_QT hx'.2.1 e1
    · cases h
  · cases h

theorem QT_unknown : QT .unknown := ⟨rfl, rfl⟩

theorem extV_QT (m : Nat) {v : SymTerm} (hv : QT v) : QT (extV m v) := by
  unfold extV
  split
  · exact QT_const _
  · split
    · rcases h : valExt false m v with _ | w
      · exact QT_unknown
      · simp only [Option.getD_some]; exact valExt_QT hv h
    · rcases h : valExt true m v with _ | w
      · exact QT_unknown
      · simp only [Option.getD_some]; exact valExt_QT hv h

theorem lookup_memQ {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a', b'⟩ := e
    simp only [List.lookup_cons] at h
    by_cases ha : a = a'
    · subst ha; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · have : (a == a') = false := by simpa using ha
      simp only [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The recorded store values, as a Boolean. -/
def stwQB (stw : List (Nat × SymTerm × SymTerm)) : Bool :=
  stw.all fun e => Sol.WarpEnv.envFreeT e.2.2 && !e.2.2.mentions PepT

set_option maxRecDepth 100000 in
theorem stwQ9 : stwQB stw9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem stwQ10 : stwQB stw10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem stwQ11 : stwQB stw11 = true := by decide +kernel

theorem stwExt_QT {T0 m : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) {s : Nat} {A V : SymTerm}
    (h : (stwExt m (stwOf T0)).lookup s = some (A, V)) : QT V := by
  have hq : stwQB (stwOf T0) = true := by
    rcases hT0 with rfl | rfl | rfl
    · exact stwQ9
    · exact stwQ10
    · exact stwQ11
  have hm : (s, A, V) ∈ stwExt m (stwOf T0) := lookup_memQ h
  simp only [stwExt, List.mem_map] at hm
  obtain ⟨e, he, hee⟩ := hm
  simp only [Prod.mk.injEq] at hee
  obtain ⟨-, -, rfl⟩ := hee
  have := List.all_eq_true.mp hq e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact extV_QT m ⟨this.1, this.2⟩

end Sol.TcAnyM
