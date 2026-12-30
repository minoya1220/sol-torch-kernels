import Sol.TcAnyM.LdDataT

/-! # The `mma.sync` data fact, for T tiles

Two `mma.sync` places at one site in one phase are one place (`mma_uniqT`); every entry of the run's
multiply table has four A operands and two B operands over row items, and four zero accumulators
(`mmaShapeX`); and `mma_dataT`: at a warp's `mma.sync`, the lanes' A and B registers hold the bf16
values the rows brought, the accumulators hold 0, and each lane's product items are the warp's
products of those fragments. The copies' sources hold bf16 values (`hMb`), a launch condition. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.TcAnyM
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## A site's `mma.sync` places lie in distinct phases -/

/-- The key tables' `mma.sync` facts: none in the prologue, the tail's within its first three phases,
and each site once per trip and once per tail phase. -/
def mmaSiteOK : Bool :=
  (preK.all fun e => e.2.1 != .mma) &&
  ((tripK.filter (·.2.1 == .mma)).map (·.2.2.1)).Nodup &&
  (tailK.all fun e => e.2.1 != .mma || decide (e.1 ≤ 1213)) &&
  ((tailK.filter (·.2.1 == .mma)).map fun e => (e.2.2.1, tb e.1)).Nodup

theorem mmaSiteOK_ok : mmaSiteOK = true := by decide

theorem lookup_mem_filter {β : Type} {L : List (Nat × Kd × β)} {k : Nat} {x : Kd × β} (h : L.lookup k = some x)
    {kd : Kd} (hk : x.1 = kd) : (k, x) ∈ L.filter (·.2.1 == kd) :=
  List.mem_filter.mpr ⟨lookup_mem' h, by simp [hk]⟩

/-- An `mma.sync` place's family, phase and site. -/
theorem mma_fam {T k s : Nat} {n : Option Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.mma, s, n)) :
    (846 ≤ k ∧ k ≤ barLast T ∧ ∃ x, tripK.lookup ((k - 846) % 578) = some x ∧ x.1 = .mma ∧ x.2.1 = s ∧
      phT T k = (k - 846) / 578 + 2 + (if (k - 846) % 578 ≤ 375 then 0 else 1)) ∨
    (barLast T < k ∧ ∃ x, tailK.lookup (k - barLast T) = some x ∧ x.1 = .mma ∧ x.2.1 = s ∧
      phT T k = T + tb (k - barLast T)) := by
  have hS := mmaSiteOK_ok
  simp only [mmaSiteOK, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hpre, -⟩, htl⟩, -⟩ := hS
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  by_cases h1 : k < 846
  · exfalso
    rw [keyF_lt h1] at hkey
    cases hx : preK.lookup k with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have := List.all_eq_true.mp hpre _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false] at this
      cases this
  by_cases h2 : k ≤ barLast T
  · left
    rw [keyF_trip (by omega) h2] at hkey
    set i := (k - 846) / 578 with hi
    set off := (k - 846) % 578 with hoff
    have hk : k = 846 + 578 * i + off := by omega
    cases hx : tripK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      refine ⟨by omega, h2, x, rfl, hkey.1, hkey.2.1, ?_⟩
      have hoff' : off < 578 := by omega
      split
      · rw [Nat.add_zero]
        refine ph_eq (p := i + 1) h9 (by unfold n_bar; omega) ?_ ?_
        · rcases Nat.eq_zero_or_pos i with h0 | h0
          · rw [h0, pos_bar_1]; omega
          · rw [pos_bar_trip (by omega) (by omega)]; omega
        · rw [pos_bar_trip (by omega) (by omega)]; omega
      · have hiT : i + 4 ≤ T := by omega
        refine ph_eq (p := i + 2) h9 (by unfold n_bar; omega) ?_ ?_
        · rw [pos_bar_trip (by omega) (by omega)]; omega
        · rw [pos_bar_trip (by omega) (by omega)]; omega
  · right
    rw [keyF_tail (by omega)] at hkey
    set off := k - barLast T with hoff
    cases hx : tailK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      refine ⟨by omega, x, rfl, hkey.1, hkey.2.1, ?_⟩
      have hm := List.all_eq_true.mp htl _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hm
      have hbT : pos_bar T (T - 1) = barLast T := by rw [pos_bar_trip (by omega) (by omega)]; omega
      have hb0 : pos_bar T T = barLast T + 520 := pos_bar_T h9
      have hb1 : pos_bar T (T + 1) = barLast T + 1040 := by
        rw [pos_bar_tail h9 (j := 1) (by omega)]; simp [tail_bar]
      have hb2 : pos_bar T (T + 2) = barLast T + 1213 := by
        rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
      unfold tb
      split
      · have := ph_eq (p := T - 1) (k := k) h9 (by unfold n_bar; omega) (by rw [hbT]; omega)
          (by rw [show T - 1 + 1 = T by omega, hb0]; omega)
        rw [this]; omega
      · split
        · exact ph_eq (p := T) h9 (by unfold n_bar; omega) (by rw [hb0]; omega) (by rw [hb1]; omega)
        · exact ph_eq (p := T + 1) h9 (by unfold n_bar; omega) (by rw [hb1]; omega) (by rw [hb2]; omega)

theorem lookup_inj' {β γ : Type} {L : List (Nat × Kd × β)} {g : Nat × Kd × β → γ} {kd : Kd}
    (hnd : ((L.filter (·.2.1 == kd)).map g).Nodup)
    {a b : Nat} {y y' : Kd × β} (ha : L.lookup a = some y) (hb : L.lookup b = some y') (hy : y.1 = kd)
    (hy' : y'.1 = kd) (hg : g (a, y) = g (b, y')) : a = b := by
  have := List.inj_on_of_nodup_map hnd (lookup_mem_filter ha hy) (lookup_mem_filter hb hy') hg
  exact (Prod.mk.inj this).1

/-- Two `mma.sync` places at one site in one phase are one place. -/
theorem mma_uniqT {T k k' s : Nat} {n n' : Option Nat} (h9 : 9 ≤ T) (hk : keyF T k = some (.mma, s, n))
    (hk' : keyF T k' = some (.mma, s, n')) (hp : phT T k = phT T k') : k = k' := by
  have hS := mmaSiteOK_ok
  simp only [mmaSiteOK, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨-, htrip⟩, -⟩, htail⟩ := hS
  simp only [decide_eq_true_eq] at htrip htail
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  rcases mma_fam h9 hk with ⟨a1, a2, x, a3, a4, a5, a6⟩ | ⟨a1, x, a3, a4, a5, a6⟩ <;>
  rcases mma_fam h9 hk' with ⟨b1, b2, x', b3, b4, b5, b6⟩ | ⟨b1, x', b3, b4, b5, b6⟩
  · have ho := lookup_inj' (g := (·.2.2.1)) htrip a3 b3 a4 b4 (by simp only [a5, b5])
    rw [ho] at a6
    split at a6 <;> split at b6 <;> omega
  · exfalso; unfold tb at b6; split at a6 <;> split at b6 <;> (try split at b6) <;> omega
  · exfalso; unfold tb at a6; split at b6 <;> split at a6 <;> (try split at a6) <;> omega
  · have hd := lookup_inj' (g := fun e => (e.2.2.1, tb e.1)) htail a3 b3 a4 b4
      (by simp only [a5, b5]; congr 1; omega)
    omega

/-! ## The `mma.sync` operands' values -/

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem ofVal_zeroT : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  simp [FP.ofVal, FP.ofBits, FloatBits.decode, FP.negInf, FP.posInf, Spec.Numerics.FloatFormat.fp32,
    FloatBits.width]

/-- A bf16 element of agreeing 32-bit values is the same. -/
theorem elem_agreeT {u v : Val 𝕜} (ha : Val.Agree .w32 u v) (hu : u.IntFits .w32) (hi : Bool) :
    PtxSem.Semantics.Tc.elemOfCell .bf16 hi u = PtxSem.Semantics.Tc.elemOfCell .bf16 hi v := by
  have h := ha.half_agree (w := .w32) (h := .w16) rfl hu hi
  simp only [PtxSem.Semantics.Tc.elemOfCell]
  cases hu' : u.half .w16 hi <;> cases hv' : v.half .w16 hi <;> rw [hu', hv'] at h <;> simp only at h
  all_goals first | rfl | (simp only [Option.bind_some]; exact h.1.ofVal_eq (by decide))

/-- An `ldmatrix` result item. -/
def isRowT : Var → Bool
  | .warpValue _ p 0 => p % 16 == 4
  | _ => false

/-- A variable (as its own low half), or the low (`false`) or high half of a pack of two variables. -/
def selVarT : SymTerm → Option (Var × Var × Bool)
  | .var x => some (x, x, false)
  | .app1 (.lo .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, false)
  | .app1 (.hi .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, true)
  | _ => none

/-- An operand term of that form over two row items. -/
def rowOpT (t : SymTerm) : Bool := match selVarT t with
  | some (x, y, _) => isRowT x && isRowT y
  | none => false

/-- The constant 0. -/
def isZeroT : SymTerm → Bool
  | .const z => decide (z = 0)
  | _ => false

omit [IsStrictOrderedRing 𝕜] in
theorem selVarT_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {x y : Var} {hi : Bool}
    (h : selVarT t = some (x, y, hi)) {a b c d : Val 𝕜} (hx : env x = some (.pair a b))
    (hy : env y = some (.pair c d)) : t.evalVal env M = if hi then env y else env x := by
  unfold selVarT at h
  split at h <;> (try simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals try (cases h; done)
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [SymTerm.evalVal, hx, hy, Option.bind_some, Bool.false_eq_true, if_false]
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [SymTerm.evalVal, hx, hy, Option.bind_some, if_true]
    rfl

theorem selVarT_rn {ρ : Var → Var} {t : SymTerm} {x y : Var} {hi : Bool} (h : selVarT t = some (x, y, hi)) :
    selVarT (rn ρ t) = some (ρ x, ρ y, hi) := by
  unfold selVarT at h
  split at h <;> (try simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals try (cases h; done)
  all_goals (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)

theorem isRowT_ρL (v : Var) : isRowT (ρL 768 v) = isRowT v := by
  cases v with
  | warpValue s p mm =>
    simp only [ρL]
    by_cases hm : movedW s p
    · simp only [hm, if_true]
      have h5 : (p + 768) % 16 = p % 16 := by omega
      cases mm <;> simp only [isRowT, h5]
    · simp [hm]
  | _ => rfl

theorem rowOpT_rn {t : SymTerm} (h : rowOpT t = true) : rowOpT (rn (ρL 768) t) = true := by
  unfold rowOpT at h ⊢
  split at h
  · rename_i x y hi hs
    rw [selVarT_rn hs]
    simp only [isRowT_ρL]; exact h
  · cases h

theorem isZeroT_rn {t : SymTerm} (h : isZeroT t = true) : isZeroT (rn (ρL 768) t) = true := by
  cases t <;> simp_all [isZeroT, rn]

/-- Four A operands, two B operands, four accumulators of 0. -/
def mmaShapeT (e : List SymTerm × List SymTerm × List SymTerm) : Prop :=
  e.1.length = 4 ∧ e.2.1.length = 2 ∧ e.2.2.length = 4 ∧ (∀ t ∈ e.1, rowOpT t = true) ∧
    (∀ t ∈ e.2.1, rowOpT t = true) ∧ ∀ t ∈ e.2.2, isZeroT t = true

def mmaShapeOKT : Bool := TL.mma.all fun (_, As, Bs, Cs) =>
  As.length == 4 && Bs.length == 2 && Cs.length == 4 && As.all rowOpT && Bs.all rowOpT && Cs.all isZeroT

set_option maxRecDepth 100000 in
theorem mmaShapeOKT_ok : mmaShapeOKT = true := by decide +kernel

theorem mmaShapeX {M : Nat} {key : Nat × Nat} {e : List SymTerm × List SymTerm × List SymTerm}
    (h : (TLx M).mma.lookup key = some e) : mmaShapeT e := by
  refine genTab_inv (P := mmaShapeT) (fun e he => ?_) (fun v v' hv hs => ?_) h
  · have := List.all_eq_true.mp mmaShapeOKT_ok e he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · obtain ⟨As, Bs, Cs⟩ := v
    simp only [mmaSh, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_, ?_, ?_⟩
    · intro t ht; simp only [List.mem_map] at ht; obtain ⟨t0, ht0, rfl⟩ := ht; exact rowOpT_rn (h4 t0 ht0)
    · intro t ht; simp only [List.mem_map] at ht; obtain ⟨t0, ht0, rfl⟩ := ht; exact rowOpT_rn (h5 t0 ht0)
    · intro t ht; simp only [List.mem_map] at ht; obtain ⟨t0, ht0, rfl⟩ := ht; exact isZeroT_rn (h6 t0 ht0)

section Vals
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {M T : Nat} (hT1 : 1 ≤ T)
  (hMb : ∀ (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
    ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
include hT1 hMb

theorem rowV_numT (s n w jj col : Nat) (hc : col < 8) :
    ∃ r : 𝕜, rowV Lg M₀ c M T s n w jj col = .num .bf16 (r : ExtReal 𝕜) := by
  have hlt : (8 * tileK T s n + (ldOC s (w * 32 + jj)).2) % (8 * T) < n_cp T := by
    show _ < 8 * T; exact Nat.mod_lt _ (by omega)
  obtain ⟨r, hr⟩ := hMb ⟨(ldOC s (w * 32 + jj)).1 % 128, Nat.mod_lt _ (by omega)⟩ _ col hlt hc
  exact ⟨r, by simp only [rowV]; rw [hr]; rfl⟩

theorem ldmV_elemT (i s j n : Nat) (hi : Bool) :
    ∃ r : 𝕜, PtxSem.Semantics.Tc.elemOfCell .bf16 hi (ldmV Lg M₀ c M T i s j n) = some (r : ExtReal 𝕜) := by
  obtain ⟨r0, h0⟩ := rowV_numT hT1 hMb s n (i / 32) (8 * j + i % 32 / 4) (2 * (i % 32 % 4)) (by omega)
  obtain ⟨r1, h1⟩ := rowV_numT hT1 hMb s n (i / 32) (8 * j + i % 32 / 4) (2 * (i % 32 % 4) + 1) (by omega)
  cases hi
  · refine ⟨r0, ?_⟩
    simp only [ldmV, Sol.Tc.ldx4Val, PtxSem.Semantics.Tc.elemOfCell, Val.half, Bool.false_eq_true, if_false,
      Option.bind_some]
    rw [h0]; simp [FP.ofVal]
  · refine ⟨r1, ?_⟩
    simp only [ldmV, Sol.Tc.ldx4Val, PtxSem.Semantics.Tc.elemOfCell, Val.half, if_true, Option.bind_some]
    rw [h1]; simp [FP.ofVal]
end Vals

section Ops
variable (Lg : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin Lg.nctaid.size) (M T T0 m : Nat)

theorem E0_rowT (i : Fin 128) {x : Var} (hx : isRowT x = true) :
    ∃ s j n, E0 Lg M₀ c M T i x = some (ldmV Lg M₀ c M T i.val s j n) := by
  cases x with
  | warpValue s p mm =>
    cases mm with
    | zero =>
      simp only [isRowT, beq_iff_eq] at hx
      refine ⟨s, p / 16 % 16, p / 256, ?_⟩
      have : ¬ (s = Sol.TcKS.GemmRun.shflSite ∧ p ≤ 1) := by omega
      simp [E0, w0, this, hx]
    | succ mm => simp [isRowT] at hx
  | _ => simp [isRowT] at hx

theorem ldmV_pairT (i s j n : Nat) : ∃ a b, (ldmV Lg M₀ c M T i s j n : Val 𝕜) = .pair a b := ⟨_, _, rfl⟩

/-- An A or B operand item: a row item, with bf16 halves. -/
theorem envT_opAB (hT1 : 1 ≤ T) (hMb : ∀ (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (i : Fin 128) (s n role j : Nat) (hr : role = 7 ∨ role = 8) {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) {t : SymTerm} (ht : opTerm role j (As, Bs, Cs) = some t) :
    ∃ u, envT Lg M₀ c M T T0 m i (tcVar s role j n) = some u ∧ ∀ hi, ∃ r : 𝕜,
      PtxSem.Semantics.Tc.elemOfCell .bf16 hi u = some (r : ExtReal 𝕜) := by
  obtain ⟨hA, hB, -, hrA, hrB, -⟩ := mmaShapeX hl
  simp only at hA hB hrA hrB
  have hj : j < 4 := by
    simp only [opTerm] at ht
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; have := (List.getElem?_eq_some_iff.mp ht).1; omega
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht
      have := (List.getElem?_eq_some_iff.mp ht).1; omega
  rw [envT_mmaOp Lg M₀ c M T T0 m i s role j n (by omega) (by omega), hl, Option.bind_some, ht, Option.bind_some]
  have hrow : rowOpT t = true := by
    simp only [opTerm] at ht
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; exact hrA t (List.mem_of_getElem? ht)
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht; exact hrB t (List.mem_of_getElem? ht)
  unfold rowOpT at hrow
  split at hrow
  · rename_i x y hi hsel
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨s1, j1, n1, hx⟩ := E0_rowT Lg M₀ c M T i hrow.1
    obtain ⟨s2, j2, n2, hy⟩ := E0_rowT Lg M₀ c M T i hrow.2
    obtain ⟨a1, b1, ha⟩ := ldmV_pairT Lg M₀ c M T i.val s1 j1 n1
    obtain ⟨a2, b2, hb⟩ := ldmV_pairT Lg M₀ c M T i.val s2 j2 n2
    rw [ha] at hx; rw [hb] at hy
    rw [selVarT_eval hsel hx hy]
    cases hi
    · refine ⟨_, hx, fun h => ?_⟩; rw [← ha]; exact ldmV_elemT hT1 hMb _ _ _ _ h
    · refine ⟨_, hy, fun h => ?_⟩; rw [← hb]; exact ldmV_elemT hT1 hMb _ _ _ _ h
  · cases hrow

/-- An accumulator operand item: 0. -/
theorem envT_opC (i : Fin 128) (s n j : Nat) {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) (hj : j < 4) :
    envT Lg M₀ c M T T0 m i (tcVar s 9 j n) = some (.int 0) := by
  obtain ⟨-, -, hlen, -, -, hz⟩ := mmaShapeX hl
  simp only at hlen hz
  have hjl : j < Cs.length := by omega
  have hz' := hz _ (List.getElem_mem hjl)
  rw [envT_mmaOp Lg M₀ c M T T0 m i s 9 j n (by omega) (by omega), hl, Option.bind_some]
  simp only [opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false,
    List.getElem?_eq_getElem hjl, Option.bind_some]
  revert hz'
  cases Cs[j] <;> simp [isZeroT, SymTerm.evalVal]

theorem realOf_coeT (r : 𝕜) : realOf (some (r : ExtReal 𝕜)) = r := rfl
end Ops

/-! ## A lane at an `mma.sync`, and the data fact -/

set_option maxRecDepth 20000 in
theorem tcCase_mmaT {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {sp : MmaShape} {ty : WgElem} {d a b c : List (Reg B32)} {f : Bool}
    (h : tcCase T defV pr gi = some r) (hgi : gi.instr = .mmaSync sp ty d a b c f) (hg : gi.guard = none) :
    ∃ m As Bs Cs, occOf T.K pr gi.site = some m ∧ T.mma.lookup (gi.site, m) = some (As, Bs, Cs) ∧
      a.length = As.length ∧ b.length = Bs.length ∧ c.length = Cs.length := by
  unfold tcCase at h
  rw [hg, hgi] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, ⟨As, Bs, Cs⟩, hl, h⟩ := h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, regsEq, beq_iff_eq] at hc
  exact ⟨m, As, Bs, Cs, hm, hl, hc.1.1.1, hc.1.2.1, hc.2.1⟩

set_option maxRecDepth 20000 in
theorem iex_mmaT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {sp : MmaShape} {ty : WgElem}
    {d a b c : List (Reg B32)} {f : Bool} (hie : iexT M T0 m pr gi = some r)
    (hgi : gi.instr = .mmaSync sp ty d a b c f) (hg : gi.guard = none) :
    ∃ n As Bs Cs, occOf TL.K pr gi.site = some n ∧ (TLx M).mma.lookup (gi.site, n) = some (As, Bs, Cs) ∧
      a.length = As.length ∧ b.length = Bs.length ∧ c.length = Cs.length := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  unfold iexT iexC at hie
  simp only [pathExecT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie
  exact tcCase_mmaT hie hgi hg

section LaneM
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- A running thread at an `mma.sync`: its place is an `mma.sync` place of the phase, keyed by the
instruction's site and its occurrence there, with the recorded operand terms. -/
theorem lane_mmaT {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m ths loc ks δ p) (t : Fin 128) {g : GInstr}
    {k : List Stmt} {sp : MmaShape} {ty : WgElem} {d a b cr : List (Reg B32)} {f : Bool}
    (hc : (ths t).cont = .instr g :: k) (hrun : (ths t).th.status = .running)
    (hg : g.instr = .mmaSync sp ty d a b cr f) :
    ∃ st0 n0 r0 As Bs Cs, gemmST M T T0 m (ks t) = some st0 ∧ st0.cont = .instr g :: k ∧
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (ths t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m t) M₀ (ths t).th ∧
      keyF T (ks t) = some (.mma, g.site, some n0) ∧ phT T (ks t) = p ∧
      OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g.site st0.regs.toSymRegs n0 ∧ iexT M T0 m st0.regs g = some r0 ∧
      (TLx M).mma.lookup (g.site, n0) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length := by
  obtain ⟨st0, hS0, hcont, hr0, hb0, -, -⟩ := tinv_atT hG t hc
  have hsc : st0.cont = .instr g :: k := by rw [← hcont, hc]
  have hnb : ∀ tgt, g.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r0, hie⟩ := iex_someT hM hT0 hm hT h4 hS0 hsc hnb
  obtain ⟨n0, As, Bs, Cs, hocc, hl, hla, hlb, hlc⟩ := iex_mmaT hie hg (guard_noneT hM hT0 hm hT h4 hS0 hsc)
  have hkd : kdOf g.instr = .mma := by rw [hg]; rfl
  have hkey := key_state hM hT0 hm hT h4 hS0 hsc (by rw [hkd]; decide)
  rw [hkd, hocc] at hkey
  have hph : phT T (ks t) = p := by
    rcases hG.stand t with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · exact hph
    · rw [hrun] at hbar; cases hbar
  exact ⟨st0, n0, r0, As, Bs, Cs, hS0, hsc, hr0, hb0, hkey, hph, occOf_sound hocc, hie, hl, hla, hlb, hlc⟩
end LaneM

section MmaD
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop} {src dst : Fin 128 → Nat → Nat}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- The `mma.sync` data fact for `T` tiles: the lanes' fragments are the rows' bf16 values and 0, and
each lane's product items are the warp's products of them. -/
theorem mma_dataT
    (hMb : ∀ (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
      iexT M T0 m s.regs gi = some r →
      SymStmtT L i.val (envT Lg M₀ c M T T0 m i) M₀ (R_env i) TL.K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs
        r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (σ : Fin 128 → Nat × (PtxSem.Symbolic.GridSoundVal.SymGlobalWrite → Prop))
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
    (d a b cr : List (Reg B32))
    (hinv : ∀ i, TInv L i.val (envT Lg M₀ c M T T0 m i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i)
      (σ i).1 (σ i).2 (s.threads i))
    (hP : PInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0) (hg : g0.instr = .mmaSync .m16n8k16 .bf16 d a b cr false) :
    ∃ (xa xb xc : Nat → Nat → 𝕜),
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
        (fun r => PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
          some (xa (t.val % 32) i : ExtReal 𝕜)) ∧
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
        (fun r => PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
          some (xb (t.val % 32) i : ExtReal 𝕜)) ∧
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (cr[i]?).bind
        (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜)) ∧
      (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
        ∀ mo, OccIs (envT Lg M₀ c M T T0 m i) M₀ TL.K g0.site s0.regs.toSymRegs mo →
        ∀ j v, ((List.range 4).map fun k =>
          (Val.num .fp32 (↑(Sol.Tc.mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
        ∀ u, envT Lg M₀ c M T T0 m i (tcVar g0.site 6 j mo) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨ks, δ, pph, hG⟩ := hP
  have huq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0 :=
    fun t _ g k hc hs => cta_uniqT hM hT0 hm hT h4 ⟨ks, δ, pph, hG⟩ t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 hs
  have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
  obtain ⟨W, -, -, hWt⟩ := warp_lanes (by omega) hgrp ht0 hc0 hkind huq
  have hlane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 n0 r0 As Bs Cs,
      (s.threads t).cont = .instr g0 :: kt ∧ gemmST M T T0 m (ks t) = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th ∧
      keyF T (ks t) = some (.mma, g0.site, some n0) ∧ phT T (ks t) = pph ∧
      OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g0.site st0.regs.toSymRegs n0 ∧ iexT M T0 m st0.regs g0 = some r0 ∧
      (TLx M).mma.lookup (g0.site, n0) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length := by
    intro t ht
    obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt t ht
    obtain ⟨st0, n0, r0, As, Bs, Cs, h⟩ := lane_mmaT hM hT0 hm hT h4 hG t hct hrun hg
    exact ⟨kt, st0, n0, r0, As, Bs, Cs, hct, h⟩
  obtain ⟨_, _, n₀, _, _, _, _, _, _, _, _, _, hkey₀, hph₀, _, _, _, _, _, _⟩ := hlane ⟨t₀, ht0⟩ rfl
  set kst := ks ⟨t₀, ht0⟩ with hkst
  have hsame : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ks t = kst := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hkey, hph, _, _, _, _, _, _⟩ := hlane t ht
    exact mma_uniqT h9 hkey hkey₀ (by rw [hph, hph₀])
  have hops : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ st0 As Bs Cs,
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th.regs ∧
      gemmST M T T0 m kst = some st0 ∧ OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g0.site st0.regs.toSymRegs n₀ ∧
      (TLx M).mma.lookup (g0.site, n₀) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length ∧
      (∀ j (x : Reg B32), a[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envT Lg M₀ c M T T0 m t) M₀ =
        envT Lg M₀ c M T T0 m t (tcVar g0.site 7 j n₀)) ∧
      (∀ j (x : Reg B32), b[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envT Lg M₀ c M T T0 m t) M₀ =
        envT Lg M₀ c M T T0 m t (tcVar g0.site 8 j n₀)) ∧
      (∀ j (x : Reg B32), cr[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envT Lg M₀ c M T T0 m t) M₀ =
        envT Lg M₀ c M T T0 m t (tcVar g0.site 9 j n₀)) := by
    intro t ht
    obtain ⟨kt, st0, n0, r0, As, Bs, Cs, _, hS0, hsc, hr0, _, hkey, _, hocc0, hie, hl, hla, hlb, hlc⟩ :=
      hlane t ht
    rw [hsame t ht] at hS0 hkey
    rw [hkey₀] at hkey
    have hn : n0 = n₀ := by simp only [Option.some.injEq, Prod.mk.injEq] at hkey; exact hkey.2.2.symm
    subst hn
    obtain ⟨-, -, -, n', hocc', ha, hb, hc, -⟩ := symStmtT_mma_inv (hinstr t kst st0 g0 kt r0 hS0 hsc hie) hg
    have hn' : n' = n0 := occIs_uniqT hocc' hocc0
    subst hn'
    exact ⟨st0, As, Bs, Cs, hr0, hS0, hocc0, hl, hla, hlb, hlc, ha, hb, hc⟩
  have hlen : a.length = 4 ∧ b.length = 2 ∧ cr.length = 4 := by
    obtain ⟨_, As, Bs, Cs, _, _, _, hl, hla, hlb, hlc, _⟩ := hops ⟨t₀, ht0⟩ rfl
    obtain ⟨h1, h2, h3, -⟩ := mmaShapeX hl
    simp only at h1 h2 h3
    exact ⟨by omega, by omega, by omega⟩
  set i₀ : Fin 128 := ⟨t₀, ht0⟩ with hi₀
  refine ⟨fragA Lg M₀ c M T i₀ g0.site n₀, fragB Lg M₀ c M T i₀ g0.site n₀, fragC Lg M₀ c M T i₀ g0.site n₀,
    ?_, ?_, ?_, ?_⟩
  · -- A
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, hla, -, -, ha, -, -⟩ := hops t ht
    have hx : e / 2 < a.length := by omega
    have hx' : a[e / 2]? = some a[e / 2] := List.getElem?_eq_getElem hx
    have hAs : opTerm 7 (e / 2) (As, Bs, Cs) = some As[e / 2] := by
      simp only [opTerm, if_true]; exact List.getElem?_eq_getElem (by omega)
    obtain ⟨u, hu, hel⟩ := envT_opAB Lg M₀ c M T T0 m (by omega) hMb t g0.site n₀ 7 (e / 2) (by omega) hl hAs
    have hev := ha (e / 2) a[e / 2] hx'
    rw [hu] at hev
    obtain ⟨hag, hfit⟩ := (hr0 B32 a[e / 2].idx).direct u hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get a[e / 2] = (s.threads t).th.regs.get (⟨a[e / 2].idx⟩ : Reg B32) := rfl
    rw [hreg, ← elem_agreeT hag hfit]
    obtain ⟨r, hr⟩ := hel (decide (e % 2 = 1))
    rw [hr]
    simp only [fragA, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envT_E1 Lg M₀ c M T T0 m t g0.site 7 (e / 2) n₀ (by omega) (by omega) (by omega) (by omega), hu,
      Option.getD_some, hr, realOf_coeT]
  · -- B
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, -, hlb, -, -, hb, -⟩ := hops t ht
    have hx : e / 2 < b.length := by omega
    have hx' : b[e / 2]? = some b[e / 2] := List.getElem?_eq_getElem hx
    have hBs : opTerm 8 (e / 2) (As, Bs, Cs) = some Bs[e / 2] := by
      simp only [opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true]
      exact List.getElem?_eq_getElem (by omega)
    obtain ⟨u, hu, hel⟩ := envT_opAB Lg M₀ c M T T0 m (by omega) hMb t g0.site n₀ 8 (e / 2) (by omega) hl hBs
    have hev := hb (e / 2) b[e / 2] hx'
    rw [hu] at hev
    obtain ⟨hag, hfit⟩ := (hr0 B32 b[e / 2].idx).direct u hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get b[e / 2] = (s.threads t).th.regs.get (⟨b[e / 2].idx⟩ : Reg B32) := rfl
    rw [hreg, ← elem_agreeT hag hfit]
    obtain ⟨r, hr⟩ := hel (decide (e % 2 = 1))
    rw [hr]
    simp only [fragB, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envT_E1 Lg M₀ c M T T0 m t g0.site 8 (e / 2) n₀ (by omega) (by omega) (by omega) (by omega), hu,
      Option.getD_some, hr, realOf_coeT]
  · -- C
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, -, -, hlc, -, -, hc⟩ := hops t ht
    have hx : e < cr.length := by omega
    have hx' : cr[e]? = some cr[e] := List.getElem?_eq_getElem hx
    have hu := envT_opC Lg M₀ c M T T0 m t g0.site n₀ e hl he
    have hev := hc e cr[e] hx'
    rw [hu] at hev
    obtain ⟨hag, -⟩ := (hr0 B32 cr[e].idx).direct _ hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get cr[e] = (s.threads t).th.regs.get (⟨cr[e].idx⟩ : Reg B32) := rfl
    rw [hreg, ← hag.ofVal_eq (F := .fp32) (by decide), ofVal_zeroT]
    simp only [fragC, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envT_E1 Lg M₀ c M T T0 m t g0.site 9 e n₀ (by omega) (by omega) (by omega) (by omega), hu,
      Option.getD_some, ofVal_zeroT, realOf_coeT]
  · -- the products
    intro i hi s0 hs0 mo hocc j v hjv u hu
    have hmo : mo = n₀ := by
      obtain ⟨st0, -, -, -, hr0, -, hocc0, -⟩ := hops i hi
      obtain ⟨s0', hs0', -, hr', -, -, -⟩ := hinv i
      rw [hs0] at hs0'; cases hs0'
      exact occ_sameT hr' hr0 hocc hocc0
    subst hmo
    have hj : j < 4 := by
      have := (List.getElem?_eq_some_iff.mp hjv).1; simpa using this
    rw [envT_prod Lg M₀ c M T T0 m i _ j _ (by omega), Option.some.injEq] at hu
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjv
    subst hu; subst hjv
    have hw : laneOf i = laneOf i₀ := laneOf_warp hi
    have e1 : fragA Lg M₀ c M T i g0.site mo = fragA Lg M₀ c M T i₀ g0.site mo := by unfold fragA; rw [hw]
    have e2 : fragB Lg M₀ c M T i g0.site mo = fragB Lg M₀ c M T i₀ g0.site mo := by unfold fragB; rw [hw]
    have e3 : fragC Lg M₀ c M T i g0.site mo = fragC Lg M₀ c M T i₀ g0.site mo := by unfold fragC; rw [hw]
    rw [e1, e2, e3]
    exact ⟨.refl _ _, trivial⟩
end MmaD

end Sol.TcAnyM.ThreadM
