import Sol.Tc.PolyCmp

/-! # A test carried through packed bytes

The kernel keeps its copies' row tests as bytes packed into a register (`selp`, `prmt`) and reads
one back with `setp.ne`. Such a term is a function of the tests it packs: with each test `q`
replaced by its value (`substQ`), it has no variable left, and its value for every choice of the
tests' values is the `j`-th test's (`predOK`, checked by evaluation). Then its value is the `j`-th
test's (`predOK_sound`). -/

namespace Sol.Tc.RowTest
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-- `t` with each subterm that is one of `ps`'s terms replaced by its value. -/
def substQ (ps : List (SymTerm × Int)) : SymTerm → SymTerm
  | .app1 f a => hit ps (.app1 f a) (.app1 f (substQ ps a))
  | .app2 f a b => hit ps (.app2 f a b) (.app2 f (substQ ps a) (substQ ps b))
  | .app3 f a b c => hit ps (.app3 f a b c) (.app3 f (substQ ps a) (substQ ps b) (substQ ps c))
  | t => hit ps t t
where
  hit (ps : List (SymTerm × Int)) (t d : SymTerm) : SymTerm :=
    match ps.find? (fun p => symTermEq t p.1) with
    | some (_, v) => .const v
    | none => d

section
variable {env : Var → Option ℤ} {ps : List (SymTerm × Int)}

theorem hit_eval (hps : ∀ p ∈ ps, p.1.eval env = some p.2) (t d : SymTerm) (hd : d.eval env = t.eval env) :
    (substQ.hit ps t d).eval env = t.eval env := by
  unfold substQ.hit
  split
  · rename_i q v hf
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only at he
    rw [(symTermEq_iff _ _).1 he, hps _ hm]
    rfl
  · exact hd

theorem eval_substQ (hps : ∀ p ∈ ps, p.1.eval env = some p.2) :
    ∀ t : SymTerm, (substQ ps t).eval env = t.eval env
  | .app1 f a => by
    simp only [substQ]
    exact hit_eval hps _ _ (by simp only [SymTerm.eval, eval_substQ hps a])
  | .app2 f a b => by
    simp only [substQ]
    exact hit_eval hps _ _ (by simp only [SymTerm.eval, eval_substQ hps a, eval_substQ hps b])
  | .app3 f a b c => by
    simp only [substQ]
    refine hit_eval hps _ _ ?_
    cases f <;> simp only [SymTerm.eval, eval_substQ hps a, eval_substQ hps b, eval_substQ hps c]
  | .const z => by simp only [substQ]; exact hit_eval hps _ _ rfl
  | .var v => by simp only [substQ]; exact hit_eval hps _ _ rfl
  | .unknown => by simp only [substQ]; exact hit_eval hps _ _ rfl

end

/-- A value with no variable is the same under any assignment. -/
theorem eval_mono {env : Var → Option ℤ} : ∀ (t : SymTerm) {v : ℤ}, t.eval (fun _ => none) = some v → t.eval env = some v
  | .const z, v, h => h
  | .var x, v, h => by simp [SymTerm.eval] at h
  | .unknown, v, h => by simp [SymTerm.eval] at h
  | .app1 f a, v, h => by
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, hf⟩ := h
    refine ⟨x, eval_mono a hx, ?_⟩
    cases f <;> simp_all [Fn1.evalIn]
  | .app2 f a b, v, h => by
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, y, hy, hf⟩ := h
    exact ⟨x, eval_mono a hx, y, eval_mono b hy, hf⟩
  | .app3 f a b c, v, h => by
    cases f
    case selp =>
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, h⟩ := h
      refine ⟨x, eval_mono a hx, ?_⟩
      split_ifs at h ⊢ <;> exact eval_mono _ h
    all_goals
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, y, hy, z, hz, hf⟩ := h
      exact ⟨x, eval_mono a hx, y, eval_mono b hy, z, eval_mono c hz, hf⟩

/-- Choice `m`'s values of `n` tests: bit `i` of `m`. -/
def bitsV (n m : Nat) : List Int := (List.range n).map fun i => if (m / 2 ^ i) % 2 = 1 then 1 else 0

/-- `P` with the tests `qs` at every choice of their values is the `j`-th test's value. -/
def predOK (qs : List SymTerm) (j : Nat) (P : SymTerm) : Bool :=
  decide (j < qs.length) && (List.range (2 ^ qs.length)).all fun m =>
    (substQ (qs.zip (bitsV qs.length m)) P).eval (fun _ => none) == some ((bitsV qs.length m).getD j 0)

theorem bitsV_of (vs : List Int) (hv : ∀ v ∈ vs, v = 0 ∨ v = 1) :
    ∃ m, m < 2 ^ vs.length ∧ bitsV vs.length m = vs := by
  induction vs with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons v vs ih =>
    obtain ⟨m, hm, he⟩ := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
    have hv0 := hv v List.mem_cons_self
    refine ⟨(if v = 1 then 1 else 0) + 2 * m, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]; split_ifs <;> omega
    · simp only [bitsV, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · rcases hv0 with rfl | rfl <;> simp
      · conv_rhs => rw [← he]
        simp only [bitsV]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, pow_succ]
        rw [Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul,
          show ((if v = 1 then 1 else 0) + 2 * m) / 2 = m by split_ifs <;> omega]

/-- Where each test reads 0 or 1, `P` reads the `j`-th test's value. -/
theorem predOK_sound {env : Var → Option ℤ} {qs : List SymTerm} {j : Nat} {P : SymTerm}
    (h : predOK qs j P = true) (vs : List Int) (hlen : vs.length = qs.length)
    (hq : ∀ (i : Nat) (q : SymTerm) (v : Int), qs[i]? = some q → vs[i]? = some v → q.eval env = some v)
    (hv : ∀ v ∈ vs, v = 0 ∨ v = 1) : P.eval env = some (vs.getD j 0) := by
  simp only [predOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hj, hall⟩ := h
  obtain ⟨m, hm, he⟩ := bitsV_of vs hv
  rw [hlen] at hm he
  have := hall m hm
  rw [he] at this
  rw [← eval_substQ (ps := qs.zip vs) (env := env) ?_ P]
  · exact eval_mono _ this
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hl : (qs.zip vs).length = qs.length := by simp [hlen]
    have hi1 : i < qs.length := hl ▸ hi
    have hi2 : i < vs.length := hlen ▸ hi1
    rw [List.getElem_zip]
    exact hq i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2)

end Sol.Tc.RowTest
