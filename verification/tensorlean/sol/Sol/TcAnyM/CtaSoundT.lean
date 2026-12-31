import Sol.TcAnyM.EpiT

/-! # The GEMM's CTA obligation for T tiles

`CTAAuxSound.ofTrace` for the 128 threads of the T-tile run with the invariant `PInvT`: every
structural obligation is proved; what is left are the data facts (the valuation's values at the
collectives, at `cp.async` and at the epilogue's shared loads, and the copies' addresses), as at
K = 512. -/

set_option linter.unusedSectionVars false
namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)
  (hinit : ∀ (i : Fin 128) (rf : RegFile 𝕜),
    (gemmST M T T0 m 0).isSome ∧ (∀ s, gemmST M T T0 m 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest → iexT M T0 m s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decS T g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin 128) k sw, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin 128), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k)

local notation "TS" => trSim hinit gemmST_next (gemmST_end hM hT0 hm hT h4) (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc

include hM hT0 hm hT h4 hinit hinstr hdec hW hWc in
/-- The GEMM's CTA obligation, from its data facts. -/
def gemmCta (hcl : L.clustered = false)
    (hldm : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (ds : List (Reg B32)) (a : Address B32),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .ldmatrix false ds a →
      ∀ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32))) →
        (∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j)) →
        (∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) →
        (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hmma : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (d a b c : List (Reg B32)),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .mmaSync .m16n8k16 .bf16 d a b c false →
      ∃ (xa xb xc : Nat → Nat → 𝕜),
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xa (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xb (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (c[i]?).bind
          (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmST M T T0 m (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map fun k =>
            (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hshfl : ∀ (s : SCTAConfig 𝕜 128) (σ : ∀ i : Fin 128, (TS i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
      (d : Reg B32) (a : Operand B32) (z : Int),
      (∀ i, (TS i).inv (σ i) (s.threads i)) → PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) →
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.instr.collective?.isSome = true → g = g0) ∧
      (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ []) ∧
      ∀ (hb : t₀ / 32 * 32 < 128) (i : Fin 128), i.val / 32 = t₀ / 32 → ∀ u, envV i (.warpValue g0.site 0 0) = some u →
        Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, hb⟩).th.eval a) ∧ u.IntFits .w32)
    (hshl : ∀ (s : SCTAConfig 𝕜 128) (i : Fin 128), PInvT L envV M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal →
      (s.threads i).th.status = .running →
      ∀ gi k, (s.threads i).cont = .instr gi :: k → ShLoadAt L i.val (envV i) gi (s.threads i).th s.sh)
    (hcpa : ∀ (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
      (gi : GInstr) (rest : List Stmt),
      TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k (fun _ => True) st → st.cont = .instr gi :: rest →
      kdOf gi.instr = .cpa → exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂ →
      sh₂.inflight = sh₁.inflight ++ [.asyncCopy (src i k) (dst i k) 16 16 i.val none])
    (hal : ∀ o q, IsCp T q → dst o q % 16 = 0)
    (hdisj : ∀ o q o' q', IsCp T q → IsCp T q' → ¬ (o' = o ∧ keyOfT T q' = keyOfT T q) →
      dst o q + 16 ≤ dst o' q' ∨ dst o' q' + 16 ≤ dst o q)
    (hsal : ∀ o q, IsCp T q → src o q % 16 = 0)
    (hR : ∀ o q c, IsCp T q → c < 8 → R_env o (src o q + 2 * c) .w16)
    (hstA : ∀ (o : Fin 128) (q a : Nat), q < endT T → kdT T q = .stsh →
      envV o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a) → a % 8 = 0)
    (hstD : ∀ (o o' : Fin 128) (q q' a a' : Nat), q < endT T → q' < endT T → kdT T q = .stsh → kdT T q' = .stsh →
      (o = o' → q ≠ q') →
      envV o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a) → envV o' (.warpValue (stSiteT M T T0 m q') 3 1) = some (.int a') →
      a + 8 ≤ a' ∨ a' + 8 ≤ a) :
    CTAAuxSound L envV M₀ R_env W_all body (fun i => TS i) :=
  CTAAuxSound.ofTrace hinit gemmST_next (gemmST_end hM hT0 hm hT h4) (gemmST_after hM hT0 hm hT h4) (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc (by decide)
    (PInvT L envV M₀ W_all src dst M T T0 m)
    (fun _ _ hP i g k hc hcol => cta_collT hM hT0 hm hT h4 hP i g k hc hcol)
    (fun _ _ hP i j _ g k g' k' hc hc' hs => cta_uniqT hM hT0 hm hT h4 hP i j g k g' k' hc hc' hs)
    hldm hmma hshfl
    (fun s i σ t' sh' hinv hloc hstep => by
      unfold SCTAConfig.step? at hstep
      split at hstep
      · exact thread_copies hM hT0 hm hT h4 hinv hloc hstep
      · cases hstep)
    (fun s _ i _ hP hrun gi k hc => hshl s i hP hrun gi k hc)
    (fun ths h => init_ctaT L envV M₀ W_all src dst M T T0 m (by omega) ths h)
    (fun s i σ t' sh' hinv hP _ hstep => by
      unfold SCTAConfig.step? at hstep
      split at hstep
      · next hrun =>
        obtain ⟨ks, δ, p, hG⟩ := hP
        exact ⟨_, δ, p, thread_step hM hT0 hm hT h4 hinstr hdec hcpa hG hrun ⟨σ.1, σ.2, hinv⟩
          (fun gi k hc => hshl s i ⟨ks, δ, p, hG⟩ hrun gi k hc) hstep
          (epi_thread hM hT0 hm hT h4 hcl hinstr hstA hstD hG ⟨σ.1, σ.2, hinv⟩ hstep)⟩
      · cases hstep)
    (fun _ _ hP hd => bar_cta hM hT0 hm hT h4 hcl hP hd)
    (fun _ hP _ => cluster_cta hP)
    (fun _ _ _ _ _ _ _ _ _ _ hP hreads hin _ => copy_cta (by omega) hal hdisj hsal hR hP hreads hin)
    (fun s σ t₀ ws ths sh' hinv hP hgrp _ hexec hshd hinf =>
      warp_cta hM hT0 hm hT h4 hinit hinstr hdec hW hWc hcl hldm hmma hshfl s σ t₀ ws ths sh' hinv hP hgrp hexec hshd hinf)

end Sol.TcAnyM.ThreadM
