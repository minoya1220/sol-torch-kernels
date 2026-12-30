import Sol.TcAnyM.EnvT
import Sol.TcAnyM.KeyT
import Sol.TcAnyM.StepT
import Sol.TcAnyM.EventG
import Sol.Tc.WarpLdm

/-! # The `ldmatrix` data fact, for T tiles

A place's key from its state (`key_state`), the tile a key reads (`tile_key`), a lane's place and
occurrence (`lane_ldT`), and `ldm_dataT`: at a warp's `ldmatrix`, each lane's row items in the
valuation are the rows the warp reads, which hold the global values the copies brought
(`ld_holdsT`). Two `ldmatrix` places at one site in one phase are one place (`ld_uniqT`), so a warp's
lanes stand at one place. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.TcAnyM
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Generic facts, as at K = 512 -/

/-- An integer agrees with a value in at most one way. -/
theorem agree_int_injT {w : Width} {a b : ℤ} {v : Val 𝕜} (ha : Val.Agree w (.int a) v)
    (hb : Val.Agree w (.int b) v) : a = b := by
  cases ha with
  | refl => cases hb with
    | refl => rfl
  | intPair w h hw hl hh ha' hb' =>
    cases hb with
    | intPair _ h' hw' hl' hh' ha'' hb'' =>
      rw [hw] at hw'; cases hw'
      have e1 := agree_int_injT hl hl'
      have e2 := agree_int_injT hh hh'
      subst e1; subst e2; rfl

/-- Two descriptions of one register file give a site one occurrence. -/
theorem occ_sameT {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {site : Nat}
    {r r' : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) (hr' : r'.DescribesVal envV M₀ rf)
    {n n' : Nat} (h : OccIs envV M₀ K site r n) (h' : OccIs envV M₀ K site r' n') : n = n' := by
  unfold OccIs at h h'
  split at h
  · rename_i hK; rw [hK] at h'; simp only at h'; omega
  · rename_i k hK
    rw [hK] at h'; simp only at h'
    obtain ⟨a1, -⟩ := (hr B32 k).direct _ h
    obtain ⟨a2, -⟩ := (hr' B32 k).direct _ h'
    have := agree_int_injT a1 a2
    omega

theorem occIs_uniqT {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {site : Nat}
    {r : SymRegs} {n m : Nat} (h₁ : OccIs envV M₀ K site r n) (h₂ : OccIs envV M₀ K site r m) : n = m := by
  unfold OccIs at h₁ h₂
  split at h₁
  · rename_i hK; rw [hK] at h₂; simp only at h₂; omega
  · rename_i k hK; rw [hK] at h₂; simp only at h₂; rw [h₁] at h₂; simpa using h₂

theorem tcCase_ldmT {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {tr : Bool} {ds : List (Reg B32)} {a : Address B32}
    (h : tcCase T defV pr gi = some r) (hgi : gi.instr = .ldmatrix tr ds a) (hg : gi.guard = none) :
    ∃ m A, occOf T.K pr gi.site = some m ∧ T.ldm.lookup (gi.site, m) = some A := by
  unfold tcCase at h
  rw [hg, hgi] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, A, hl, -⟩ := h
  exact ⟨m, A, hm, hl⟩

section KeyState
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hM hT0 hm hT h4 in
/-- A trace place whose head is a non-plain instruction: its key is the instruction's kind, site and
occurrence in that state. -/
theorem key_state {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) (hkd : kdOf gi.instr ≠ .other) :
    keyF T k = some (kdOf gi.instr, gi.site, occOf Sol.TcKS.GemmRunG.TL.K s.regs gi.site) := by
  have hk := (head_info_T hM hT0 hm hT h4 hs hc).1
  obtain ⟨c, hc1, hc2⟩ := keyF_at (M := M) hM hT0 hm hT h4 hk
  rw [← hc2]
  have hex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmST_exc hM hT0 hm hT h4 k s hs hx; rw [hc] at this; cases this
  rw [gemmST_eq, hc1, Option.bind_some] at hs
  unfold cdecode at hs
  cases hfr : c.fr with
  | nil =>
    rw [hfr] at hs; simp only [List.mapM_nil, Option.pure_def, Option.map_some, Option.some.injEq] at hs
    rw [← hs] at hc; cases hc
  | cons f fs =>
    rw [hfr] at hs
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hs
    cases hf : f.dec Sol.Tc.Gemm.body with
    | none => rw [hf] at hs; simp at hs
    | some st =>
      rw [hf] at hs
      cases hl : fs.mapM (Frame.dec Sol.Tc.Gemm.body) with
      | none => rw [hl] at hs; simp at hs
      | some l =>
        rw [hl] at hs
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hs
        rw [← hs] at hc hex
        simp only [List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        unfold tcInfo
        simp only at hex
        rw [hex, hfr]
        simp only [Bool.false_eq_true, ite_false, hf, hkd, ← hs]
end KeyState

/-! ## The tile an `ldmatrix` key reads -/

/-- The tables' tile facts: each `ldmatrix` key's occurrence gives its family's tile. -/
def ldTileOK : Bool :=
  let G := fun s => s = 614 ∨ s = 615 ∨ s = 619 ∨ s = 620
  (preK.all fun e => e.2.1 != .ldm || ((preLd.lookup e.1).map (·.1) == some 0 && !decide (G e.2.2))) &&
  (tripK.all fun e => e.2.1 != .ldm ||
    (tripLd.lookup e.1).map (·.1) == some (if G e.2.2.1 then e.2.2.2 + 1 else e.2.2.2)) &&
  (tailK.all fun e => e.2.1 != .ldm || match e.2.2.2, (tailLd.lookup e.1).map (·.1) with
    | some d, some y => decide (1 ≤ d ∧ d ≤ 3) &&
        (if G e.2.2.1 then (decide (2 ≤ d) && y == d - 1) || (d == 1 && y == 3) else y == d)
    | _, _ => false)

theorem ldTileOK_ok : ldTileOK = true := by decide

/-- An `ldmatrix` key's tile is the tile its place reads. -/
theorem tile_key {T k s n : Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.ldm, s, some n)) :
    tileK T s n = ldTile T k := by
  have hO := ldTileOK_ok
  simp only [ldTileOK, Bool.and_eq_true] at hO
  obtain ⟨⟨hOp, hOt⟩, hOl⟩ := hO
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  have hfam := ld_fam h9 hkey
  unfold tileK ldTile
  by_cases h1 : k < 846
  · rw [if_pos h1]
    rw [keyF_lt h1] at hkey
    cases hx : preK.lookup k with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      obtain ⟨hk1, hk2, hk3⟩ := hkey
      have hm := List.all_eq_true.mp hOp _ (lookup_mem' hx)
      simp only [hk1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hm
      rw [hk2] at hm
      rw [if_neg hm.2]; omega
  · rw [if_neg h1]
    by_cases h2 : k ≤ barLast T
    · rw [if_pos h2]
      rw [keyF_trip (by omega) h2] at hkey
      cases hx : tripK.lookup ((k - 846) % 578) with
      | none => rw [hx] at hkey; cases hkey
      | some x =>
        rw [hx] at hkey
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨hk1, hk2, hk3⟩ := hkey
        have hm := List.all_eq_true.mp hOt _ (lookup_mem' hx)
        simp only [hk1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
        rw [hk2] at hm
        obtain ⟨-, -, y', hy', -, -, hle⟩ := (hfam.resolve_left (fun h => h1 h.1)).resolve_right (fun h => absurd h.1 (by omega))
        rw [hy'] at hm ⊢
        simp only [Option.map_some, Option.some.injEq, Option.getD_some] at hm ⊢
        rw [← hk3]
        by_cases hG : s = 614 ∨ s = 615 ∨ s = 619 ∨ s = 620
        · rw [if_pos hG] at hm ⊢; rw [if_pos (by omega)]; omega
        · rw [if_neg hG] at hm ⊢; omega
    · rw [if_neg h2]
      rw [keyF_tail (by omega)] at hkey
      cases hx : tailK.lookup (k - barLast T) with
      | none => rw [hx] at hkey; cases hkey
      | some x =>
        obtain ⟨xk, xs, xd⟩ := x
        rw [hx] at hkey
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨hk1, hk2, hk3⟩ := hkey
        subst hk1 hk2
        have hm := List.all_eq_true.mp hOl _ (lookup_mem' hx)
        simp only [bne_self_eq_false, Bool.false_or] at hm
        cases xd with
        | none => simp at hm
        | some d =>
          cases hy : tailLd.lookup (k - barLast T) with
          | none => rw [hy] at hm; simp at hm
          | some y =>
            rw [hy] at hm
            simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq] at hm
            simp only [tOcc, Option.some.injEq] at hk3
            obtain ⟨hd, hm⟩ := hm
            simp only [Option.map_some, Option.getD_some]
            by_cases hG : xs = 614 ∨ xs = 615 ∨ xs = 619 ∨ xs = 620
            · rw [if_pos hG] at hm ⊢
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
              rcases hm with ⟨h2d, hyd⟩ | ⟨hd1, hy3⟩
              · rw [if_pos (by omega)]; omega
              · rw [if_neg (by omega)]; omega
            · rw [if_neg hG] at hm ⊢
              simp only [beq_iff_eq] at hm
              omega

/-! ## A lane at an `ldmatrix` -/

section Lane0
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hM hT0 hm hT h4 in
/-- A trace place's instruction is unguarded. -/
theorem guard_noneT {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) : gi.guard = none := by
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  have := List.all_eq_true.mp instrsOK_ok gi hmem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this.1

include hM hT0 hm hT h4 in
/-- An instruction place of the trace has a result from the executor. -/
theorem iex_someT {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) (hnb : ∀ tgt, gi.instr ≠ .bra tgt) : ∃ r, iexT M T0 m s.regs gi = some r := by
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmST_exc hM hT0 hm hT h4 k s hs hx; rw [hc] at this; cases this
  cases hie : iexT M T0 m s.regs gi with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have ht : tstep (iexT M T0 m) (decS T) s = none := by rw [tstep_instr hnex hc hnb]; simp [tinstr, hie]
    rcases gemmST_end hM hT0 hm hT h4 k s hs ht with h | h
    · rw [hc] at h; cases h
    · rw [hnex] at h; cases h
end Lane0

set_option maxRecDepth 20000 in
/-- The executor at an `ldmatrix`: the site's occurrence and its table entry. -/
theorem iex_ldmT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {tr : Bool}
    {ds : List (Reg B32)} {a : Address B32} (hie : iexT M T0 m pr gi = some r) (hgi : gi.instr = .ldmatrix tr ds a)
    (hg : gi.guard = none) :
    ∃ n A, occOf TL.K pr gi.site = some n ∧ (TLx M).ldm.lookup (gi.site, n) = some A := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  unfold iexT iexC at hie
  simp only [pathExecT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie
  exact tcCase_ldmT hie hgi hg

section Lane
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

/-- A thread at an instruction stands at its invariant's place in the trace. -/
theorem tinv_atT {envV : Fin 128 → Var → Option (Val 𝕜)} {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜}
    {ks δ : Fin 128 → Nat} {p : Nat} (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) (t : Fin 128)
    {g : GInstr} {k : List Stmt} (hc : (ths t).cont = .instr g :: k) :
    TInv L t.val (envV t) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all t) (ks t) (fun _ => True) (ths t) := by
  rcases hG.pos t with ⟨-, h0⟩ | hTi
  · rw [hc] at h0
    have hb : body = .instr g := (List.cons.inj h0).1.symm
    have := body_tagT
    rw [hb] at this
    cases this
  · exact hTi

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- A running thread at an `ldmatrix`: its place is an `ldmatrix` place of the phase, keyed by the
instruction's site and its occurrence there. -/
theorem lane_ldT {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m ths loc ks δ p) (t : Fin 128) {g : GInstr}
    {k : List Stmt} {ds : List (Reg B32)} {a : Address B32}
    (hc : (ths t).cont = .instr g :: k) (hrun : (ths t).th.status = .running)
    (hg : g.instr = .ldmatrix false ds a) :
    ∃ st0 n0 r0, gemmST M T T0 m (ks t) = some st0 ∧ st0.cont = .instr g :: k ∧
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (ths t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m t) M₀ (ths t).th ∧
      keyF T (ks t) = some (.ldm, g.site, some n0) ∧ phT T (ks t) = p ∧
      OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g.site st0.regs.toSymRegs n0 ∧ iexT M T0 m st0.regs g = some r0 := by
  obtain ⟨st0, hS0, hcont, hr0, hb0, -, -⟩ := tinv_atT hG t hc
  have hsc : st0.cont = .instr g :: k := by rw [← hcont, hc]
  have hnb : ∀ tgt, g.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r0, hie⟩ := iex_someT hM hT0 hm hT h4 hS0 hsc hnb
  obtain ⟨n0, A, hocc, -⟩ := iex_ldmT hie hg (guard_noneT hM hT0 hm hT h4 hS0 hsc)
  have hkd : kdOf g.instr = .ldm := by rw [hg]; rfl
  have hkey := key_state hM hT0 hm hT h4 hS0 hsc (by rw [hkd]; decide)
  rw [hkd, hocc] at hkey
  have hph : phT T (ks t) = p := by
    rcases hG.stand t with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · exact hph
    · rw [hrun] at hbar; cases hbar
  exact ⟨st0, n0, r0, hS0, hsc, hr0, hb0, hkey, hph, occOf_sound hocc, hie⟩
end Lane

/-- An `ldmatrix` place lies in phase 2 to `T + 2`. -/
theorem ld_ph_le {T k s : Nat} {n : Option Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.ldm, s, n)) :
    phT T k ≤ T + 2 := by
  rcases ld_fam h9 hkey with ⟨-, h, -⟩ | ⟨-, -, y, -, -, h, h'⟩ | ⟨-, y, -, -, h⟩
  · omega
  · omega
  · rw [h]; unfold tb; split <;> (try split) <;> omega

/-- Thread `t`'s copy at an `ldmatrix` place: its index. -/
theorem ldCopy_eq {T k s t : Nat} {n : Option Nat} (hkey : keyF T k = some (.ldm, s, n)) :
    ldCopy T k t = ((ldOC s t).1, 8 * ldTile T k + (ldOC s t).2) := by
  unfold ldCopy; rw [hkey]; rfl

theorem ldOC_ch (s t : Nat) : (ldOC s t).2 < 8 := by unfold ldOC; exact Nat.mod_lt _ (by omega)

section Ldm
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop} {src dst : Fin 128 → Nat → Nat}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- The `ldmatrix` data fact for `T` tiles: each lane's row items are the rows the warp reads. -/
theorem ldm_dataT (hcl : L.clustered = false)
    (hsrc : ∀ o q, src o q = srcQ Lg M₀ c M T o q) (hdst : ∀ o q, dst o q = dstT T o q)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
      iexT M T0 m s.regs gi = some r →
      SymStmtT L i.val (envT Lg M₀ c M T T0 m i) M₀ (R_env i) TL.K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs
        r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (σ : Fin 128 → Nat × (PtxSem.Symbolic.GridSoundVal.SymGlobalWrite → Prop))
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
    (ds : List (Reg B32)) (a : Address B32)
    (hinv : ∀ i, TInv L i.val (envT Lg M₀ c M T T0 m i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i)
      (σ i).1 (σ i).2 (s.threads i))
    (hP : PInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0) (hg : g0.instr = .ldmatrix false ds a)
    (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜)
    (hq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32)))
    (hp : ∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j))
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) :
    ∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
      ∀ mo, OccIs (envT Lg M₀ c M T T0 m i) M₀ TL.K g0.site s0.regs.toSymRegs mo →
      ∀ j v, ((List.range 4).map (Sol.Tc.ldx4Val V (i.val % 32)))[j]? = some v →
      ∀ u, envT Lg M₀ c M T T0 m i (tcVar g0.site 4 j mo) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32 := by
  intro i hi s0 hs0 mo hocc j v hjv u hu
  have h9 : 9 ≤ T := by omega
  obtain ⟨ks, δ, pph, hG⟩ := hP
  have huq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0 :=
    fun t _ g k hc hs => cta_uniqT hM hT0 hm hT h4 ⟨ks, δ, pph, hG⟩ t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 hs
  have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
  obtain ⟨W, -, -, hWt⟩ := warp_lanes (by omega) hgrp ht0 hc0 hkind huq
  -- the lanes' common place
  have hlane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 n0 r0, (s.threads t).cont = .instr g0 :: kt ∧
      gemmST M T T0 m (ks t) = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th ∧
      keyF T (ks t) = some (.ldm, g0.site, some n0) ∧ phT T (ks t) = pph ∧
      OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g0.site st0.regs.toSymRegs n0 ∧ iexT M T0 m st0.regs g0 = some r0 := by
    intro t ht
    obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt t ht
    obtain ⟨st0, n0, r0, h⟩ := lane_ldT hM hT0 hm hT h4 hG t hct hrun hg
    exact ⟨kt, st0, n0, r0, hct, h⟩
  obtain ⟨_, st₀, n₀, r₀, _, hS₀, _, _, _, hkey₀, hph₀, _, _⟩ := hlane ⟨t₀, ht0⟩ rfl
  set kst := ks ⟨t₀, ht0⟩ with hkst
  have hsame : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ks t = kst := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, hkey, hph, _, _⟩ := hlane t ht
    exact ld_uniqT h9 hkey hkey₀ (by rw [hph, hph₀])
  -- every lane's occurrence is the place's
  have hocc_lane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 r0, (s.threads t).cont = .instr g0 :: kt ∧
      gemmST M T T0 m kst = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m t) M₀ (s.threads t).th ∧
      OccIs (envT Lg M₀ c M T T0 m t) M₀ TL.K g0.site st0.regs.toSymRegs n₀ ∧ iexT M T0 m st0.regs g0 = some r0 := by
    intro t ht
    obtain ⟨kt, st0, n0, r0, hct, hS0, hsc, hr0, hb0, hkey, -, hocc0, hie⟩ := hlane t ht
    rw [hsame t ht] at hS0 hkey
    rw [hkey₀] at hkey
    have hn : n0 = n₀ := by simp only [Option.some.injEq, Prod.mk.injEq] at hkey; exact hkey.2.2.symm
    subst hn
    exact ⟨kt, st0, r0, hct, hS0, hsc, hr0, hb0, hocc0, hie⟩
  -- lane `i`'s occurrence
  have hmo : mo = n₀ := by
    obtain ⟨-, st0, -, -, hS0, -, hr0, -, hocc0, -⟩ := hocc_lane i hi
    obtain ⟨s0', hs0', -, hr', -, -, -⟩ := hinv i
    rw [hs0] at hs0'; cases hs0'
    exact occ_sameT hr' hr0 hocc hocc0
  subst hmo
  have hple : pph ≤ T + 2 := by rw [← hph₀]; exact ld_ph_le h9 hkey₀
  have htile := tile_key h9 hkey₀
  -- the rows: lane `jj`'s row holds the copy's global values
  have hrow : ∀ jj, jj < 32 → ∀ cc, cc < 8 → rowV Lg M₀ c M T g0.site mo (i.val / 32) jj cc = V jj cc ∧
      (V jj cc).IntFits .w16 := by
    intro jj hjj cc hcc
    have htl : t₀ / 32 * 32 + jj < 128 := by omega
    set t : Fin 128 := ⟨t₀ / 32 * 32 + jj, htl⟩ with ht
    have htw : t.val / 32 = t₀ / 32 := by simp only [ht]; omega
    have htm : t.val % 32 = jj := by simp only [ht]; omega
    obtain ⟨kt, st0, r0, -, hS0, hsc, hr0, hb0, hocc0, hie⟩ := hocc_lane t htw
    obtain ⟨-, -, -, n', hocc', haddr, -⟩ := symStmtT_ldm_inv (hinstr t kst st0 g0 kt r0 hS0 hsc hie) hg
    have hn' : n' = mo := occIs_uniqT hocc' hocc0
    subst hn'
    have hqa := haddr (s.threads t).th (q jj) hr0 hb0 (by rw [hq t htw, htm])
    obtain ⟨A, hA⟩ : ∃ A, (TLx M).ldm.lookup (g0.site, n') = some A := by
      obtain ⟨m1, A, hm1, hl1⟩ := iex_ldmT hie hg (guard_noneT hM hT0 hm hT h4 hS0 hsc)
      have : m1 = n' :=
        occIs_uniqT (occOf_sound (envV := envT Lg M₀ c M T T0 m t) (M₀ := M₀) hm1) hocc0
      subst this
      exact ⟨A, hl1⟩
    obtain ⟨hlt, hev⟩ := ld_addr hM h9 h4 hkey₀ hA t.isLt
    rw [envT_ldmAddr, hA, Option.bind_some, hev, Option.map_some, Option.some.injEq, Val.int.injEq] at hqa
    rw [ldCopy_eq hkey₀] at hlt hqa
    simp only at hlt hqa
    set ch := (ldOC g0.site t.val).2 with hchd
    set cp := 8 * ldTile T kst + ch with hcp
    set o : Fin 128 := ⟨(ldOC g0.site t.val).1, hlt⟩ with ho
    have hok := ld_ok h9 hkey₀ (ldOC_ch g0.site t.val)
    rw [← hchd, ← hcp] at hok
    have hhold := ld_holdsT h9 hdst hG hok hph₀ hple o
    rw [hdst, hsrc, dstT, keyOfT_cp h9 hok.1, srcQ, cnt_cp h9 hok.1] at hhold
    have hpj : p jj = q jj := by
      have := hp jj hjj
      simp only [Launch.sharedCell, hcl, Bool.not_false, ↓reduceIte, Option.some.injEq] at this
      exact this.symm
    have hqd : q jj = dstK o.val (keyCp cp) := by
      show q jj = dstK (ldOC g0.site t.val).1 (keyCp cp); omega
    have h1 := hv jj hjj cc hcc
    rw [hpj, hqd, show s.sh.shared = s.sh.toCTALocal.shared from rfl, hhold cc hcc] at h1
    have hit : i.val / 32 * 32 + jj = t.val := by show i.val / 32 * 32 + jj = t₀ / 32 * 32 + jj; rw [hi]
    have hof : (⟨(ldOC g0.site (i.val / 32 * 32 + jj)).1 % 128, Nat.mod_lt _ (by omega)⟩ : Fin 128) = o := by
      apply Fin.ext; simp only [ho, hit]; exact Nat.mod_eq_of_lt hlt
    simp only [rowV]
    rw [hof, htile, hit, ← hchd, ← hcp, Nat.mod_eq_of_lt (show cp < 8 * T from hok.1), h1, Option.getD_some]
    exact ⟨rfl, hM16 _ _ h1⟩
  -- the items
  have hj : j < 4 := by
    have := (List.getElem?_eq_some_iff.mp hjv).1; simpa using this
  have hvj : v = Sol.Tc.ldx4Val V (i.val % 32) j := by
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjv
    exact hjv.symm
  rw [envT_ldm Lg M₀ c M T T0 m i _ j mo (by omega), Option.some.injEq] at hu
  subst hu; subst hvj
  have hl := Nat.mod_lt i.val (show 32 > 0 by omega)
  have heq : ldmV Lg M₀ c M T i.val g0.site j mo = Sol.Tc.ldx4Val V (i.val % 32) j := by
    simp only [ldmV, Sol.Tc.ldx4Val]
    rw [(hrow _ (by omega) _ (by omega)).1, (hrow _ (by omega) _ (by omega)).1]
  rw [heq]
  exact ⟨.refl _ _, ⟨.w16, rfl, (hrow _ (by omega) _ (by omega)).2, (hrow _ (by omega) _ (by omega)).2⟩⟩
end Ldm

end Sol.TcAnyM.ThreadM
