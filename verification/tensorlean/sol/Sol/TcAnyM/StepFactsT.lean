import Sol.TcAnyM.GInvT

/-! # Place facts for the thread step of the CTA invariant, for T tiles -/

set_option linter.unusedSectionVars false

namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open Sol.Tc.Gemm (body flat)

/-! ## Only place 0 stands for the whole body -/

theorem subAt_le : ∀ (s : Stmt) (p : List Nat) (t : Stmt), subAt s p = some t → sizeOf t ≤ sizeOf s
  | s, [], t, h => by simp [subAt] at h; subst h; exact le_rfl
  | .skip, _ :: _, t, h => by simp [subAt] at h
  | .instr _, _ :: _, t, h => by simp [subAt] at h
  | .seq a b, 0 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .seq a b, 1 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .seq a b, (_ + 2) :: p, t, h => by simp [subAt] at h
  | .ite c a b, 1 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .ite c a b, 2 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .ite c a b, 0 :: p, t, h => by simp [subAt] at h
  | .ite c a b, (_ + 3) :: p, t, h => by simp [subAt] at h
  | .doWhile b c, 0 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .doWhile b c, (_ + 1) :: p, t, h => by simp [subAt] at h

theorem subAt_lt : ∀ (s : Stmt) (i : Nat) (p : List Nat) (t : Stmt), subAt s (i :: p) = some t → sizeOf t < sizeOf s
  | .skip, _, _, t, h => by simp [subAt] at h
  | .instr _, _, _, t, h => by simp [subAt] at h
  | .seq a b, 0, p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .seq a b, 1, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .seq a b, _ + 2, p, t, h => by simp [subAt] at h
  | .ite c a b, 1, p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .ite c a b, 2, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .ite c a b, 0, p, t, h => by simp [subAt] at h
  | .ite c a b, _ + 3, p, t, h => by simp [subAt] at h
  | .doWhile b c, 0, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .doWhile b c, _ + 1, p, t, h => by simp [subAt] at h


/-- No frame is the whole body or its test. -/
def FrOK (fr : List Frame) : Prop := ∀ f ∈ fr, f ≠ .sub [] ∧ f ≠ .test []

theorem ctstep_frOK {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool}
    {c c' : CSt} {r : PureExecResult} (hc : FrOK c.fr) (h : ctstep B e d c = some (c', r)) : FrOK c'.fr := by
  obtain ⟨fr, regs, ex⟩ := c
  simp only at hc
  unfold ctstep at h
  simp only at h
  split at h
  · cases h
  rcases fr with _ | ⟨f, k⟩
  · simp at h
  have hk : FrOK k := fun g hg => hc g (List.mem_cons_of_mem _ hg)
  have hf := hc f (List.mem_cons_self ..)
  simp only at h
  split at h <;> (try (cases h; done))
  all_goals (try (unfold ctinstr at h))
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals (try (cases h; done))
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h)
  all_goals (simp only [FrOK, List.mem_cons, forall_eq_or_imp] at hk hf ⊢)
  all_goals simp_all

theorem runT_frOK {M T T0 m : Nat} : ∀ n c, runT M T T0 m (n + 1) = some c → FrOK c.fr
  | 0, c, h => by
    have e : (runT M T T0 m 1).map (·.fr) = some [.sub [0], .sub [1]] := by rfl
    rw [h] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [e]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp
  | n + 1, c, h => by
    unfold runT at h
    rw [Sol.Tc.SymTc.cstepN_succ] at h
    cases hc : cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) (n + 1) cs0 with
    | none => rw [hc] at h; cases h
    | some c0 =>
      rw [hc] at h
      simp only [Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨⟨c1, r⟩, hstep, rfl⟩ := h
      exact ctstep_frOK (runT_frOK n c0 hc) hstep

/-- Only place 0 of the T-tile trace stands for the whole body. -/
theorem gemmST_body {M T T0 m k : Nat} {s : TSt} (h : gemmST M T T0 m k = some s) (hc : s.cont = [body]) : k = 0 := by
  rcases k with _ | k
  · rfl
  exfalso
  rw [gemmST_eq] at h
  cases hr : runT M T T0 m (k + 1) with
  | none => rw [hr] at h; cases h
  | some c =>
    rw [hr] at h
    have hok := runT_frOK k c hr
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only at hc
    subst hc
    obtain ⟨fr, regs, ex⟩ := c
    simp only at hl hok
    rcases fr with _ | ⟨f, fs⟩
    · simp at hl
    obtain ⟨st', l', hst', hfs, hll⟩ := mapM_cons_some hl
    simp only [List.cons.injEq] at hll
    obtain ⟨rfl, -⟩ := hll
    have hf := hok f (List.mem_cons_self ..)
    have htag := body_tagT
    cases f with
    | sub p =>
      rcases p with _ | ⟨i, p⟩
      · exact hf.1 rfl
      · have := subAt_lt body i p body hst'; omega
    | test p =>
      simp only [Frame.dec] at hst'
      split at hst' <;> simp at hst'
      rw [← hst'] at htag; simp [stmtTagIsSeqT] at htag
    | skip =>
      simp only [Frame.dec, Option.some.injEq] at hst'
      rw [← hst'] at htag; simp [stmtTagIsSeqT] at htag

/-! ## Each place's kind and the counts -/

theorem kdT_any {T k : Nat} {kd : Kd} (hn : notable kd = true) : (kdF T k).any (· == kd) = true ↔ kdT T k = kd := by
  unfold kdT
  cases h : kdF T k with
  | none => simp only [Option.any_none, Bool.false_eq_true, Option.getD_none, false_iff]; intro h'; subst h'; simp [notable] at hn
  | some kd' => simp

theorem cm_succT (T k : Nat) : cmT T (k + 1) = cmT T k + (if kdT T k = .commit then 1 else 0) := by
  unfold cmT; rw [cntT_succ]
  congr 1
  by_cases h : kdT T k = .commit
  · rw [if_pos ((kdT_any (by decide)).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((kdT_any (by decide)).mp h')), if_neg h]

theorem ph_succT (T k : Nat) : phT T (k + 1) = phT T k + (if kdT T k = .bar then 1 else 0) := by
  unfold phT; rw [cntT_succ]
  congr 1
  by_cases h : kdT T k = .bar
  · rw [if_pos ((kdT_any (by decide)).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((kdT_any (by decide)).mp h')), if_neg h]

theorem cm_monoT {T a b : Nat} (h : a ≤ b) : cmT T a ≤ cmT T b := cntT_mono _ _ h

def stvOK_trip : Bool := (List.range 578).all fun k => tripTab.lookup k != some .stvsh
theorem stvOK_trip_ok : stvOK_trip = true := by decide +kernel
def stvOK_tail : Bool := (List.range 1476).all fun k => tailTab.lookup k != some .stvsh
theorem stvOK_tail_ok : stvOK_tail = true := by decide +kernel
def stvOK_pre : Bool := (List.range 846).all fun k => preTab.lookup k != some .stvsh || decide (k < 312)
theorem stvOK_pre_ok : stvOK_pre = true := by decide +kernel

theorem kdT_some {T k : Nat} {kd : Kd} (h : kdT T k = kd) (hn : kd ≠ .other) : kdF T k = some kd := by
  unfold kdT at h; cases hf : kdF T k with
  | none => rw [hf] at h; exact absurd h.symm hn
  | some kd' => rw [hf] at h; simp only [Option.getD_some] at h; rw [h]

/-- The zero-fill stores come in the prologue, before the first barrier. -/
theorem stv_pre {T k : Nat} (h9 : 9 ≤ T) (h : kdT T k = .stvsh) : k < 312 := by
  have hq := kdT_some h (by decide)
  have hb : 1221 ≤ barLast T := by unfold barLast; omega
  rcases Nat.lt_or_ge k 846 with h1 | h1
  · rw [kdF_at_pre h1] at hq
    have := all_at stvOK_pre_ok h1; simp [hq] at this; exact this
  · exfalso
    rcases Nat.lt_or_ge (barLast T) k with h2 | h2
    · rw [kdF_at_tail h2] at hq
      rcases Nat.lt_or_ge (k - barLast T) 1476 with h3 | h3
      · have := all_at stvOK_tail_ok h3; simp [hq] at this
      · rw [tail_none h3] at hq; cases hq
    · rw [kdF_at_trip h1 h2] at hq
      have := all_at stvOK_trip_ok (x := (k - 846) % 578) (Nat.mod_lt _ (by omega)); simp [hq] at this

/-- A barrier at a place before the end is one of the barrier places. -/
theorem bar_iffT {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) : kdT T k = .bar ↔ ∃ p, p < n_bar T ∧ pos_bar T p = k :=
  (kdT_any (by decide)).symm.trans (kdF_bar h9 hk)

theorem cpa_iffT {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) : kdT T k = .cpa ↔ IsCp T k :=
  (kdT_any (by decide)).symm.trans (kdF_cp h9 hk)

theorem cpa_ltT {T q : Nat} (h9 : 9 ≤ T) (hq : IsCp T q) : 351 ≤ q ∧ q < endT T := by
  obtain ⟨c, hc, rfl⟩ := hq
  refine ⟨?_, pos_cp_end h9 hc⟩
  rcases Nat.eq_zero_or_pos c with rfl | h
  · decide
  · have := pos_cp_lt (c := 0) h; have h0 : pos_cp 0 = 351 := by decide
    omega

theorem keys_atT {T k q : Nat} (h9 : 9 ≤ T) (hk : IsCp T k) (hq : IsCp T q) (hlt : q < k)
    (hkey : keyOfT T q = keyOfT T k) : cmT T q < cmT T k ∧ cmT T q < lwT T k := by
  obtain ⟨c, hc, rfl⟩ := hk
  obtain ⟨c', hc', rfl⟩ := hq
  rw [keyOfT_cp h9 hc, keyOfT_cp h9 hc'] at hkey
  have hcc : c' < c := by
    by_contra h
    rcases Nat.lt_or_ge c c' with h' | h'
    · have := pos_cp_lt h'; omega
    · obtain rfl : c = c' := by omega
      omega
  exact keys_cp h9 hc hcc hkey

theorem latest_succT {T q k : Nat} : LatestT T q (k + 1) ↔ LatestT T q k ∧ (IsCp T k → q < k → keyOfT T k ≠ keyOfT T q) := by
  constructor
  · intro h
    exact ⟨fun q' hq' h1 h2 => h q' hq' h1 (by omega), fun hk hlt => h k hk hlt (by omega)⟩
  · rintro ⟨h, hk⟩ q' hq' h1 h2
    rcases Nat.lt_or_ge q' k with h3 | h3
    · exact h q' hq' h1 h3
    · obtain rfl : q' = k := by omega
      exact hk hq' h1

theorem ph_smallT {T k : Nat} (h9 : 9 ≤ T) (hk : k ≤ 312) : phT T k = 0 := by
  have := cntT_mono (· == .bar) T (show k ≤ pos_bar T 0 by simp [pos_bar, pre_bar]; omega)
  rw [cnt_bar h9 (by unfold n_bar; omega)] at this
  unfold phT; omega

theorem commitF_selfT {src dst : Fin 128 → Nat → Nat} {δ : Fin 128 → Nat} {i : Fin 128} {T q k : Nat}
    (hcm : cmT T (k + 1) = cmT T k + 1) (hq : cmT T q ≤ cmT T k) :
    commitF i.val (cmT T k + δ i) (opOfT src dst T δ i q k) = opOfT src dst T δ i q (k + 1) := by
  simp only [opOfT, hcm]
  by_cases h : cmT T q < cmT T k
  · simp [commitF, h, show cmT T q < cmT T k + 1 by omega]
  · have : cmT T q = cmT T k := by omega
    simp [commitF, h, this]

theorem commitF_otherT {src dst : Fin 128 → Nat → Nat} {δ : Fin 128 → Nat} {i o : Fin 128} {T q k g : Nat}
    (hne : o ≠ i) : commitF i.val g (opOfT src dst T δ o q k) = opOfT src dst T δ o q k := by
  have hv : o.val ≠ i.val := fun h => hne (Fin.ext h)
  simp only [opOfT]
  split_ifs <;> simp [commitF, hv]

end Sol.TcAnyM.ThreadM
