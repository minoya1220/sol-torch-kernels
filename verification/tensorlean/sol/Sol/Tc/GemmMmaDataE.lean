import Sol.Tc.GemmLdmDataE
import Sol.Tc.GemmMmaDataG

/-! # The `mma.sync` data fact

At a warp's `mma.sync`, the lanes' A and B registers hold the bf16 values the rows brought from
global memory, their accumulators hold 0, and each lane's product items in the valuation are the
products of those fragments (`mma_data`). -/

namespace Sol.Tc.GemmEnvE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
  Sol.Tc.GemmInvE Sol.Tc.GemmAddrE
open Sol.Tc.GemmInvG (cpaPos ph cm lw barsL keyOf epiStart Latest cmsL waitsL)
open Sol.Tc.GemmPosG (Kd kdOf)
open Sol.Tc.GemmAddrG (ldEnt ldAddr keyAt rowOp selVar isRow isZero)
open Sol.Tc.GemmEnvG (ofVal_zero elem_agree selVar_eval ldEnt_lt cpaPos_getD_mem realOf_coe ldIdx opTerm laneOf realOf tcVar_p laneOf_warp laneOf_self mma_uniq occ_same)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le mmaShapeOK_ok mmaSitePhOK_ok)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section Vals
variable {M₀ : Mem 𝕜} {av : Nat → Int}
  (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → szN av o q = 16 → cc < 8 → ∃ r : 𝕜, M₀.load (srcN av o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
include hMb

omit hMb in
omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem ofVal_bf16_zero : FP.ofVal (𝕜 := 𝕜) .bf16 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  simp [FP.ofVal, FP.ofBits, FloatBits.decode, FP.negInf, FP.posInf, Spec.Numerics.FloatFormat.bf16,
    FloatBits.width]

/-- A row element is a bf16 value: the global value, or the zero of a row past the matrix. -/
theorem rowV_num (pi w jj c : Nat) (hc : c < 8) : ∃ r : 𝕜, FP.ofVal .bf16 (rowV av M₀ pi w jj c) = some (r : ExtReal 𝕜) := by
  obtain ⟨h1, h2⟩ := ldEnt_lt pi (w * 32 + jj)
  simp only [rowV]
  split_ifs with hz
  · obtain ⟨r, hr⟩ := hMb _ _ c h1 (cpaPos_getD_mem h2) hz hc
    exact ⟨r, by rw [hr, Option.getD_some]; simp [FP.ofVal]⟩
  · exact ⟨0, ofVal_bf16_zero⟩

theorem ldmV_elem (i s j n : Nat) (hi : Bool) :
    ∃ r : 𝕜, PtxSem.Semantics.Tc.elemOfCell .bf16 hi (ldmV av M₀ i s j n) = some (r : ExtReal 𝕜) := by
  obtain ⟨r0, h0⟩ := rowV_num hMb (ldIdx s n) (i / 32) (8 * j + i % 32 / 4) (2 * (i % 32 % 4)) (by omega)
  obtain ⟨r1, h1⟩ := rowV_num hMb (ldIdx s n) (i / 32) (8 * j + i % 32 / 4) (2 * (i % 32 % 4) + 1) (by omega)
  cases hi
  · refine ⟨r0, ?_⟩
    simp only [ldmV, ldx4Val, PtxSem.Semantics.Tc.elemOfCell, Val.half, Bool.false_eq_true, if_false,
      Option.bind_some]
    exact h0
  · refine ⟨r1, ?_⟩
    simp only [ldmV, ldx4Val, PtxSem.Semantics.Tc.elemOfCell, Val.half, if_true, Option.bind_some]
    exact h1
end Vals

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

/-- An A or B operand item: a row item, with bf16 halves. -/
theorem envV_opAB (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → szN (aOf L c) o q = 16 → cc < 8 → ∃ r : 𝕜, M₀.load (srcN (aOf L c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (i : Fin 128) (s n role j : Nat) (hr : role = 7 ∨ role = 8) {As Bs Cs : List SymTerm}
    (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {t : SymTerm} (ht : opTerm role j (As, Bs, Cs) = some t) :
    ∃ u, envV L M₀ c i (tcVar s role j n) = some u ∧ ∀ hi, ∃ r : 𝕜,
      PtxSem.Semantics.Tc.elemOfCell .bf16 hi u = some (r : ExtReal 𝕜) := by
  have hj : j < 4 := by
    simp only [opTerm] at ht
    have hc := List.all_eq_true.mp mmaShapeOK_ok _ (Sol.Tc.GemmAddrG.lookup_mem (mmaL_eq ▸ hl))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; have := (List.getElem?_eq_some_iff.mp ht).1; omega
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht
      have := (List.getElem?_eq_some_iff.mp ht).1; omega
  rw [envV_mmaOp L M₀ c i s role j n (by omega) (by omega), hl, Option.bind_some, ht, Option.bind_some]
  have hrow : rowOp t = true := by
    have hc := List.all_eq_true.mp mmaShapeOK_ok _ (Sol.Tc.GemmAddrG.lookup_mem (mmaL_eq ▸ hl))
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    simp only [opTerm] at ht
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; exact hc.1.1.2 t (List.mem_of_getElem? ht)
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht; exact hc.1.2 t (List.mem_of_getElem? ht)
  unfold rowOp at hrow
  split at hrow
  · rename_i x y hi hsel
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨s1, j1, n1, hx⟩ := E0_row L M₀ c i hrow.1
    obtain ⟨s2, j2, n2, hy⟩ := E0_row L M₀ c i hrow.2
    obtain ⟨a1, b1, ha⟩ := ldmV_pair L M₀ c i.val s1 j1 n1
    obtain ⟨a2, b2, hb⟩ := ldmV_pair L M₀ c i.val s2 j2 n2
    rw [ha] at hx; rw [hb] at hy
    rw [selVar_eval hsel hx hy]
    cases hi
    · refine ⟨_, hx, fun h => ?_⟩; rw [← ha]; exact ldmV_elem hMb _ _ _ _ h
    · refine ⟨_, hy, fun h => ?_⟩; rw [← hb]; exact ldmV_elem hMb _ _ _ _ h
  · cases hrow

/-- An accumulator operand item: 0. -/
theorem envV_opC (i : Fin 128) (s n j : Nat) {As Bs Cs : List SymTerm}
    (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) (hj : j < 4) :
    envV L M₀ c i (tcVar s 9 j n) = some (.int 0) := by
  have hc := List.all_eq_true.mp mmaShapeOK_ok _ (Sol.Tc.GemmAddrG.lookup_mem (mmaL_eq ▸ hl))
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  have hlen := hc.1.1.1.2
  have hjl : j < Cs.length := by omega
  have hz := hc.2 _ (List.getElem_mem hjl)
  rw [envV_mmaOp L M₀ c i s 9 j n (by omega) (by omega), hl, Option.bind_some]
  simp only [opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false,
    List.getElem?_eq_getElem hjl, Option.bind_some]
  revert hz
  cases Cs[j] <;> simp [isZero, SymTerm.evalVal]

theorem realOf_coe (r : 𝕜) : realOf (some (r : ExtReal 𝕜)) = r := rfl

set_option maxRecDepth 20000 in
theorem tcCaseS_mma {T : TcCfgS} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {sp : MmaShape} {ty : WgElem} {d a b c : List (Reg B32)} {f : Bool}
    (h : tcCaseS T defV pr gi = some r) (hgi : gi.instr = .mmaSync sp ty d a b c f) (hg : gi.guard = none) :
    ∃ m As Bs Cs, occOf T.K pr gi.site = some m ∧ T.mma.lookup (gi.site, m) = some (As, Bs, Cs) ∧
      a.length = As.length ∧ b.length = Bs.length ∧ c.length = Cs.length := by
  unfold tcCaseS at h
  rw [hg, hgi] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, ⟨As, Bs, Cs⟩, hl, h⟩ := h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, regsEq, beq_iff_eq] at hc
  exact ⟨m, As, Bs, Cs, hm, hl, hc.1.1.1, hc.1.2.1, hc.2.1⟩

set_option maxRecDepth 20000 in
theorem iex_mma {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {sp : MmaShape} {ty : WgElem}
    {d a b c : List (Reg B32)} {f : Bool} (hie : iex pr gi = some r) (hgi : gi.instr = .mmaSync sp ty d a b c f)
    (hg : gi.guard = none) :
    ∃ m As Bs Cs, occOf K pr gi.site = some m ∧ mmaL.lookup (gi.site, m) = some (As, Bs, Cs) ∧
      a.length = As.length ∧ b.length = Bs.length ∧ c.length = Cs.length := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi) = some r := hie
  simp only [pathExecTS, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie'
  exact tcCaseS_mma (T := TLS) hie' hgi hg

theorem mma_pos {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) (hd : kdAt m k = .mma) : k < kE ∧ k ∈ mmaPosL := by
  have hkE : k < kE := by
    by_contra hc
    have := Sol.Tc.GemmBridgeE.tail_other hm (j := k - kE) (by simp only [endV] at hk; omega)
    rw [show kE + (k - kE) = k by omega, hd] at this
    cases this
  refine ⟨hkE, Sol.Tc.GemmEnvG.mma_pos (by omega) ?_⟩
  rw [← Sol.Tc.GemmBridgeE.kdAt_eq m hkE]; exact hd

section Lane
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst szs : Fin 128 → Nat → Nat} {mv : Fin 128 → Nat}

set_option maxRecDepth 20000 in
/-- A running thread at an `mma.sync`: its place is an `mma.sync` place of the phase, keyed by the
instruction's site and its occurrence there, with the recorded operand terms. -/
theorem lane_mma {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L (envV Lg M₀ c) M₀ W_all src dst szs mv ths loc ks δ p) (t : Fin 128) {g : GInstr} {k : List Stmt}
    {sp : MmaShape} {ty : WgElem} {d a b cr : List (Reg B32)} {f : Bool}
    (hc : (ths t).cont = .instr g :: k) (hrun : (ths t).th.status = .running)
    (hg : g.instr = .mmaSync sp ty d a b cr f) :
    ∃ st0 n0 r0 As Bs Cs, gemmSV (mv t) (ks t) = some st0 ∧ st0.cont = .instr g :: k ∧
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (ths t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c t) M₀ (ths t).th ∧
      ks t ∈ mmaPosL ∧ ph (ks t) = p ∧ keyAt (ks t) = (g.site, n0) ∧
      OccIs (envV Lg M₀ c t) M₀ K g.site st0.regs.toSymRegs n0 ∧ iex st0.regs g = some r0 ∧
      mmaL.lookup (g.site, n0) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length := by
  obtain ⟨st0, hS0, hcont, hr0, hb0, -, -⟩ := tinv_at hG t hc
  have hsc : st0.cont = .instr g :: k := by rw [← hcont, hc]
  have hm := hG.var t
  obtain ⟨hk, htab, -, hkd⟩ := head_info hm hS0 hsc
  have hkd' : kdAt (mv t) (ks t) = .mma := by rw [hkd, hg]; rfl
  have hnb : ∀ tgt, g.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r0, hie⟩ := iex_some hm hS0 hsc hnb
  obtain ⟨n0, As, Bs, Cs, hocc, hl, hla, hlb, hlc⟩ := iex_mma hie hg (guard_none hm hS0 hsc)
  obtain ⟨hkE, hpos⟩ := mma_pos hm hk hkd'
  have hph : ph (ks t) = p := by
    rcases hG.stand t with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · exact hph
    · rw [hrun] at hbar; cases hbar
  refine ⟨st0, n0, r0, As, Bs, Cs, hS0, hsc, hr0, hb0, hpos, hph, ?_, occOf_sound hocc, hie,
    hl, hla, hlb, hlc⟩
  simp only [keyAt, ← Sol.Tc.GemmBridgeE.tabAt_eq' (mv t) hkE, htab, hocc, Option.getD_some, Nat.add_sub_cancel]
end Lane

section Mma
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop} {mv : Fin 128 → Nat}

set_option maxRecDepth 20000 in
/-- The `mma.sync` data fact: the lanes' fragments are the rows' bf16 values and 0, and each lane's
product items are the warp's products of them. -/
theorem mma_data
    (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → szN (aOf Lg c) o q = 16 → cc < 8 → ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmSV (mv i) k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV Lg M₀ c i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (σ : Fin 128 → Nat × (SymGlobalWrite → Prop))
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
    (d a b cr : List (Reg B32))
    (hinv : ∀ i, TInv L i.val (envV Lg M₀ c i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) (σ i).1 (σ i).2 (s.threads i))
    (hP : PInv L (envV Lg M₀ c) M₀ W_all (fun o q => srcN (aOf Lg c) o.val q) (fun o q => dstN o.val q)
      (fun o q => szN (aOf Lg c) o.val q) mv s.threads s.sh.toCTALocal)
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
      (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmSV (mv i) (σ i).1 = some s0 →
        ∀ m, OccIs (envV Lg M₀ c i) M₀ K g0.site s0.regs.toSymRegs m →
        ∀ j v, ((List.range 4).map fun k =>
          (Val.num .fp32 (↑(Sol.Tc.mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
        ∀ u, envV Lg M₀ c i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) := by
  obtain ⟨ks, δ, pph, hG⟩ := hP
  have huq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0 :=
    fun t _ g k hc hs => cta_uniq L (envV Lg M₀ c) M₀ W_all _ _ _ mv ⟨ks, δ, pph, hG⟩ t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 hs
  have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
  obtain ⟨W, -, -, hWt⟩ := warp_lanes (by omega) hgrp ht0 hc0 hkind huq
  have hlane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 n0 r0 As Bs Cs,
      (s.threads t).cont = .instr g0 :: kt ∧ gemmSV (mv t) (ks t) = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c t) M₀ (s.threads t).th ∧
      ks t ∈ mmaPosL ∧ ph (ks t) = pph ∧ keyAt (ks t) = (g0.site, n0) ∧
      OccIs (envV Lg M₀ c t) M₀ K g0.site st0.regs.toSymRegs n0 ∧ iex st0.regs g0 = some r0 ∧
      mmaL.lookup (g0.site, n0) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length := by
    intro t ht
    obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt t ht
    obtain ⟨st0, n0, r0, As, Bs, Cs, h⟩ := lane_mma hG t hct hrun hg
    exact ⟨kt, st0, n0, r0, As, Bs, Cs, hct, h⟩
  obtain ⟨_, _, n₀, _, _, _, _, _, _, _, _, _, hk₀, hph₀, hkey₀, _, _, _, _, _, _⟩ := hlane ⟨t₀, ht0⟩ rfl
  set kst := ks ⟨t₀, ht0⟩ with hkst
  have hsame : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ks t = kst := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk, hph, hkey, _, _, _, _, _, _⟩ := hlane t ht
    exact mma_uniq hk hk₀ (by rw [hkey, hkey₀]) (by rw [hph, hph₀])
  -- each lane: at the common place and occurrence, its operands as the valuation's items
  have hops : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ st0 As Bs Cs,
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (s.threads t).th.regs ∧
      gemmSV (mv t) kst = some st0 ∧ OccIs (envV Lg M₀ c t) M₀ K g0.site st0.regs.toSymRegs n₀ ∧
      mmaL.lookup (g0.site, n₀) = some (As, Bs, Cs) ∧ a.length = As.length ∧ b.length = Bs.length ∧
      cr.length = Cs.length ∧
      (∀ j (x : Reg B32), a[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envV Lg M₀ c t) M₀ =
        envV Lg M₀ c t (tcVar g0.site 7 j n₀)) ∧
      (∀ j (x : Reg B32), b[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envV Lg M₀ c t) M₀ =
        envV Lg M₀ c t (tcVar g0.site 8 j n₀)) ∧
      (∀ j (x : Reg B32), cr[j]? = some x → (st0.regs.toSymRegs.get B32 x.idx).evalVal (envV Lg M₀ c t) M₀ =
        envV Lg M₀ c t (tcVar g0.site 9 j n₀)) := by
    intro t ht
    obtain ⟨kt, st0, n0, r0, As, Bs, Cs, _, hS0, hsc, hr0, _, _, _, hkey, hocc0, hie, hl, hla, hlb, hlc⟩ :=
      hlane t ht
    rw [hsame t ht] at hS0 hkey
    rw [hkey₀] at hkey
    have hn : n0 = n₀ := (Prod.mk.inj hkey).2.symm
    subst hn
    obtain ⟨-, -, -, n', hocc', ha, hb, hc, -⟩ := symStmtT_mma_inv (hinstr t kst st0 g0 kt r0 hS0 hsc hie) hg
    have hn' : n' = n0 := Sol.Tc.GemmAddrG.occIs_uniq hocc' hocc0
    subst hn'
    exact ⟨st0, As, Bs, Cs, hr0, hS0, hocc0, hl, hla, hlb, hlc, ha, hb, hc⟩
  -- the operand lengths
  have hlen : a.length = 4 ∧ b.length = 2 ∧ cr.length = 4 := by
    obtain ⟨_, As, Bs, Cs, _, _, _, hl, hla, hlb, hlc, _⟩ := hops ⟨t₀, ht0⟩ rfl
    have hc := List.all_eq_true.mp mmaShapeOK_ok _ (Sol.Tc.GemmAddrG.lookup_mem (mmaL_eq ▸ hl))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨by omega, by omega, by omega⟩
  set i₀ : Fin 128 := ⟨t₀, ht0⟩ with hi₀
  refine ⟨fragA Lg M₀ c i₀ g0.site n₀, fragB Lg M₀ c i₀ g0.site n₀, fragC Lg M₀ c i₀ g0.site n₀,
    ?_, ?_, ?_, ?_⟩
  · -- A
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, hla, -, -, ha, -, -⟩ := hops t ht
    have hx : e / 2 < a.length := by omega
    have hx' : a[e / 2]? = some a[e / 2] := List.getElem?_eq_getElem hx
    have hAs : opTerm 7 (e / 2) (As, Bs, Cs) = some As[e / 2] := by
      simp only [opTerm, if_true]; exact List.getElem?_eq_getElem (by omega)
    obtain ⟨u, hu, hel⟩ := envV_opAB Lg M₀ c hMb t g0.site n₀ 7 (e / 2) (by omega) hl hAs
    have hev := ha (e / 2) a[e / 2] hx'
    rw [hu] at hev
    obtain ⟨hag, hfit⟩ := (hr0 B32 a[e / 2].idx).direct u hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get a[e / 2] = (s.threads t).th.regs.get (⟨a[e / 2].idx⟩ : Reg B32) := rfl
    rw [hreg, ← elem_agree hag hfit]
    obtain ⟨r, hr⟩ := hel (decide (e % 2 = 1))
    rw [hr]
    simp only [fragA, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envV_E1 Lg M₀ c t g0.site 7 (e / 2) n₀ (by omega) (by omega) (by omega) (by omega), hu, Option.getD_some, hr,
      realOf_coe]
  · -- B
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, -, hlb, -, -, hb, -⟩ := hops t ht
    have hx : e / 2 < b.length := by omega
    have hx' : b[e / 2]? = some b[e / 2] := List.getElem?_eq_getElem hx
    have hBs : opTerm 8 (e / 2) (As, Bs, Cs) = some Bs[e / 2] := by
      simp only [opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true]
      exact List.getElem?_eq_getElem (by omega)
    obtain ⟨u, hu, hel⟩ := envV_opAB Lg M₀ c hMb t g0.site n₀ 8 (e / 2) (by omega) hl hBs
    have hev := hb (e / 2) b[e / 2] hx'
    rw [hu] at hev
    obtain ⟨hag, hfit⟩ := (hr0 B32 b[e / 2].idx).direct u hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get b[e / 2] = (s.threads t).th.regs.get (⟨b[e / 2].idx⟩ : Reg B32) := rfl
    rw [hreg, ← elem_agree hag hfit]
    obtain ⟨r, hr⟩ := hel (decide (e % 2 = 1))
    rw [hr]
    simp only [fragB, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envV_E1 Lg M₀ c t g0.site 8 (e / 2) n₀ (by omega) (by omega) (by omega) (by omega), hu, Option.getD_some, hr,
      realOf_coe]
  · -- C
    intro t ht e he
    obtain ⟨st0, As, Bs, Cs, hr0, -, -, hl, -, -, hlc, -, -, hc⟩ := hops t ht
    have hx : e < cr.length := by omega
    have hx' : cr[e]? = some cr[e] := List.getElem?_eq_getElem hx
    have hu := envV_opC Lg M₀ c t g0.site n₀ e hl he
    have hev := hc e cr[e] hx'
    rw [hu] at hev
    obtain ⟨hag, -⟩ := (hr0 B32 cr[e].idx).direct _ hev
    rw [hx', Option.bind_some]
    have hreg : (s.threads t).th.regs.get cr[e] = (s.threads t).th.regs.get (⟨cr[e].idx⟩ : Reg B32) := rfl
    rw [hreg, ← hag.ofVal_eq (F := .fp32) (by decide), ofVal_zero]
    simp only [fragC, laneOf_self (show t.val / 32 = i₀.val / 32 from ht)]
    rw [← envV_E1 Lg M₀ c t g0.site 9 e n₀ (by omega) (by omega) (by omega) (by omega), hu, Option.getD_some, ofVal_zero,
      realOf_coe]
  · -- the products
    intro i hi s0 hs0 m hocc j v hjv u hu
    have hm : m = n₀ := by
      obtain ⟨st0, -, -, -, hr0, -, hocc0, -⟩ := hops i hi
      obtain ⟨s0', hs0', -, hr', -, -, -⟩ := hinv i
      rw [hs0] at hs0'; cases hs0'
      exact occ_same hr' hr0 hocc hocc0
    subst hm
    have hj : j < 4 := by
      have := (List.getElem?_eq_some_iff.mp hjv).1; simpa using this
    rw [envV_prod Lg M₀ c i _ j _ (by omega), Option.some.injEq] at hu
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjv
    subst hu; subst hjv
    have hw : laneOf i = laneOf i₀ := laneOf_warp hi
    have e1 : fragA Lg M₀ c i g0.site m = fragA Lg M₀ c i₀ g0.site m := by unfold fragA; rw [hw]
    have e2 : fragB Lg M₀ c i g0.site m = fragB Lg M₀ c i₀ g0.site m := by unfold fragB; rw [hw]
    have e3 : fragC Lg M₀ c i g0.site m = fragC Lg M₀ c i₀ g0.site m := by unfold fragC; rw [hw]
    rw [e1, e2, e3]
    exact ⟨.refl _ _, trivial⟩
end Mma

end Sol.Tc.GemmEnvE
