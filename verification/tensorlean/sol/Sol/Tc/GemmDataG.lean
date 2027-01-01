import Sol.Tc.GemmEnvG
import Sol.Tc.GemmCpaG
import Sol.Tc.GemmShflTabG
import Sol.Tc.GemmMmaTabG
import Reconstruct.FootprintCertExt
import PtxSem.Semantics.MemoryCells

/-! # Facts under the warp items' values

What the values of the `ldmatrix`, shuffle, `mma.sync` and shared-load items rest on in the trace: each one's place
and occurrence, the shapes of the recorded terms, and agreement of values bit by bit. The values themselves are in
`Sol.Tc.GemmLdmDataE`, `GemmShflDataE`, `GemmMmaDataE` and `GemmEpiDataE`. -/

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
  Sol.Tc.GemmInvG Sol.Tc.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StepVal
open Sol.Tc.Gemm (body flat)
open Checks

variable [GK] [Checks]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## `ldmatrix` -/

/-- An integer agrees with a value in at most one way. -/
theorem agree_int_inj {w : Width} {a b : ℤ} {v : Val 𝕜} (ha : Val.Agree w (.int a) v)
    (hb : Val.Agree w (.int b) v) : a = b := by
  cases ha with
  | refl => cases hb with
    | refl => rfl
  | intPair w h hw hl hh ha' hb' =>
    cases hb with
    | intPair _ h' hw' hl' hh' ha'' hb'' =>
      rw [hw] at hw'; cases hw'
      have e1 := agree_int_inj hl hl'
      have e2 := agree_int_inj hh hh'
      subst e1; subst e2; rfl

/-- Two descriptions of one register file give a site one occurrence. -/
theorem occ_same {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {site : Nat}
    {r r' : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) (hr' : r'.DescribesVal envV M₀ rf)
    {n n' : Nat} (h : OccIs envV M₀ K site r n) (h' : OccIs envV M₀ K site r' n') : n = n' := by
  unfold OccIs at h h'
  split at h
  · rename_i hK; rw [hK] at h'; simp only at h'; omega
  · rename_i k hK
    rw [hK] at h'; simp only at h'
    obtain ⟨a1, -⟩ := (hr B32 k).direct _ h
    obtain ⟨a2, -⟩ := (hr' B32 k).direct _ h'
    have := agree_int_inj a1 a2
    omega

theorem ld_pos {k : Nat} (hk : k < nEnd) (hd : kdAt k = .ldm) : k ∈ ldmPosL := by
  have := List.all_eq_true.mp ldPosOK_ok k (List.mem_range.mpr hk)
  rw [hd] at this
  simpa using this

theorem ld_uniq {k k' : Nat} (hk : k ∈ ldmPosL) (hk' : k' ∈ ldmPosL) (hs : (keyAt k).1 = (keyAt k').1)
    (hp : ph k = ph k') : k = k' := by
  have hnd := ldSitePhOK_ok
  simp only [ldSitePhOK, decide_eq_true_eq] at hnd
  have := List.inj_on_of_nodup_map hnd hk hk'
  exact this (by rw [hs, hp])

/-! ## The shuffle -/

theorem shfl_pos {k : Nat} (hk : k < nEnd) (h : (tabAt k).1.1 = shflSite + 1) : k < 312 := by
  have := List.all_eq_true.mp shflPosOK_ok k (List.mem_range.mpr hk)
  simpa only [h, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] using this

theorem shfl_site {g : GInstr} (hm : g ∈ flat body) (hs : isShfl g.instr = true) : g.site = shflSite := by
  have := List.all_eq_true.mp shflSiteOK_ok g hm
  simp only [hs, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem pairs_shfl {i : Instr} {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c m : Operand B32}
    (h : i.pairs (.shfl mode d p a b c m) = true) : isShfl i = true := by
  cases i <;> simp_all [Instr.pairs, isShfl]

/-! ## The epilogue -/

theorem ldsOK_ok : ldsOK = true := by decide +kernel

theorem ph8 {k : Nat} (hk : k ≤ nEnd) : ph k = (nT + 4) ↔ (578 * nT + 761) ≤ k := by
  have := List.all_eq_true.mp ph8OK_ok k (List.mem_range.mpr (by omega))
  by_cases h1 : ph k = (nT + 4) <;> by_cases h2 : (578 * nT + 761) ≤ k <;> simp_all

theorem no_ldsh {g : GInstr} (hm : g ∈ flat body) {t : ITy} {d : Reg B32} {a : Address Space.shared.addrTy}
    (hg : g.instr = .ld .shared t .w32 d a) : False := by
  have := List.all_eq_true.mp ldsOK_ok g hm
  rw [hg] at this; simp at this

theorem ldv_shape {g : GInstr} (hm : g ∈ flat body) {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} (hg : g.instr = .ldv .shared t .w32 ds a) : t.width = .w32 ∧ ds.length = 4 := by
  have := List.all_eq_true.mp ldsOK_ok g hm
  rw [hg] at this; simpa using this

/-- A tid-only term that is integer-only for some variables is for `tid` alone. -/
theorem isIntOnly_tid {d : Var → Bool} : ∀ {t : SymTerm}, isTidOnlyIntTerm t = true → isIntOnly d t = true →
    isIntOnly (fun v => v == .tid) t = true
  | .const _, _, _ => rfl
  | .unknown, h, _ => by simp [isTidOnlyIntTerm] at h
  | .var v, h, _ => by cases v <;> simp_all [isTidOnlyIntTerm, isIntOnly]
  | .app1 f a, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨hi.1, isIntOnly_tid h.2 hi.2⟩
  | .app2 f a b, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨⟨hi.1.1, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
  | .app3 f a b c, h, hi => by
    simp only [isIntOnly, Bool.and_eq_true] at hi ⊢
    cases f <;> simp only [isTidOnlyIntTerm, Bool.and_eq_true] at h <;>
      first
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tid h.1.1 hi.1.1.2⟩, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tid h.1.1.2 hi.1.1.2⟩, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
      | simp at h

theorem partAt_fits {w u : Val 𝕜} {h : Nat} (hf : w.IntFits .w64) (hp : w.partAt 1 h = some u) : u.IntFits .w32 := by
  cases w with
  | pair lo hi =>
    obtain ⟨hh, hhalf, hlo, hhi⟩ := hf
    simp only [Width.half?, Option.some.injEq] at hhalf
    subst hhalf
    simp only [Val.partAt] at hp
    split_ifs at hp with h1 h2 h3 <;> simp_all
  | int _ => simp [Val.partAt] at hp
  | num _ _ => simp [Val.partAt] at hp

/-! ## `mma.sync` -/

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem ofVal_zero : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  simp [FP.ofVal, FP.ofBits, FloatBits.decode, FP.negInf, FP.posInf, Spec.Numerics.FloatFormat.fp32,
    FloatBits.width]

/-- A bf16 element of agreeing 32-bit values is the same. -/
theorem elem_agree {u v : Val 𝕜} (ha : Val.Agree .w32 u v) (hu : u.IntFits .w32) (hi : Bool) :
    PtxSem.Semantics.Tc.elemOfCell .bf16 hi u = PtxSem.Semantics.Tc.elemOfCell .bf16 hi v := by
  have h := ha.half_agree (w := .w32) (h := .w16) rfl hu hi
  simp only [PtxSem.Semantics.Tc.elemOfCell]
  cases hu' : u.half .w16 hi <;> cases hv' : v.half .w16 hi <;> rw [hu', hv'] at h <;> simp only at h
  all_goals first | rfl | (simp only [Option.bind_some]; exact h.1.ofVal_eq (by decide))

omit [IsStrictOrderedRing 𝕜] in
theorem selVar_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {x y : Var} {hi : Bool}
    (h : selVar t = some (x, y, hi)) {a b c d : Val 𝕜} (hx : env x = some (.pair a b))
    (hy : env y = some (.pair c d)) : t.evalVal env M = if hi then env y else env x := by
  unfold selVar at h
  split at h <;> (try simp only [Option.some.injEq, Prod.mk.injEq] at h)
  all_goals try (cases h; done)
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [SymTerm.evalVal, hx, hy, Option.bind_some, Bool.false_eq_true, if_false]
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [SymTerm.evalVal, hx, hy, Option.bind_some, if_true]
    rfl

theorem ldEnt_lt (pi t : Nat) : (ldEnt pi t).1 < 128 ∧ (ldEnt pi t).2 < 8 * nT := by
  simp only [ldEnt]
  have h0 : 0 < 8 * nT := by have := nT_ge; omega
  have h : (ldTab.getD pi []).getD t 0 < 8192 ∧ (ldTab.getD pi []).getD t 0 % 64 < 8 * nT := by
    rcases Nat.lt_or_ge pi ldTab.length with hp | hp
    · have e1 : ldTab.getD pi [] = ldTab[pi] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      rw [e1]
      have hrow := List.all_eq_true.mp ldTabOK_ok _ (List.getElem_mem hp)
      rcases Nat.lt_or_ge t ldTab[pi].length with ht | ht
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        simpa using List.all_eq_true.mp hrow _ (List.getElem_mem ht)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]; simpa using h0
    · have e1 : ldTab.getD pi [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, Option.getD_none]
      rw [e1]; simpa using h0
  exact ⟨by omega, h.2⟩

theorem cpaPos_getD_mem {i : Nat} (hi : i < (8 * nT)) : cpaPos.getD i 0 ∈ cpaPos := by
  have hl : i < cpaPos.length := by have := cpa_len; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

theorem E0_row (i : Fin 128) {x : Var} (hx : isRow x = true) : ∃ s j n, E0 L M₀ c i x = some (ldmV (aOf L c) M₀ i.val s j n) := by
  cases x with
  | warpValue s p m =>
    cases m with
    | zero =>
      simp only [isRow, beq_iff_eq] at hx
      refine ⟨s, p / 16 % 16, p / 256, ?_⟩
      have : ¬ (s = shflSite ∧ p ≤ 1) := by omega
      simp [E0, w0, this, hx]
    | succ m => simp [isRow] at hx
  | _ => simp [isRow] at hx

theorem ldmV_pair (i s j n : Nat) : ∃ a b, (ldmV (aOf L c) M₀ i s j n : Val 𝕜) = .pair a b := ⟨_, _, rfl⟩

theorem realOf_coe (r : 𝕜) : realOf (some (r : ExtReal 𝕜)) = r := rfl

theorem mma_pos {k : Nat} (hk : k < nEnd) (hd : kdAt k = .mma) : k ∈ mmaPosL := by
  have := List.all_eq_true.mp mmaPosOK_ok k (List.mem_range.mpr hk)
  rw [hd] at this
  simpa using this

theorem mma_uniq {k k' : Nat} (hk : k ∈ mmaPosL) (hk' : k' ∈ mmaPosL) (hs : (keyAt k).1 = (keyAt k').1)
    (hp : ph k = ph k') : k = k' := by
  have hnd := mmaSitePhOK_ok
  simp only [mmaSitePhOK, decide_eq_true_eq] at hnd
  exact List.inj_on_of_nodup_map hnd hk hk' (by rw [hs, hp])

end Sol.Tc.GemmEnvG
