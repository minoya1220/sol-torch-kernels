import Sol.Tc.LdmExec
import Sol.Tc.WarpShfl
import Sol.Tc.CtaTc

/-! # The CTA obligation on the trace simulation (`CTAAuxSound.ofTrace`)

`CTAAuxSound.ofTc` with each thread's simulation the trace one (`trSim`). The obligations are the
same, but every one sees each thread's simulation state, whose first part is the thread's place in
the trace; the kernel's invariant `P` (over the threads and the CTA-local state) is stated by
those places. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The warp collectives the trace CTA proof handles: `TcCollOK`'s, and the broadcast shuffle
`shfl.sync.idx.b32 d, a, 0, 31, -1`. -/
def TrCollOK (i : Instr) : Prop :=
  TcCollOK i ∨ ∃ d a z, i = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) ∧ z % 2 ^ 32 = 2 ^ 32 - 1

theorem pairAt_false_of_tr {ws : List (Nat × Waiting 𝕜)} {q : Nat × Waiting 𝕜} {ws' : List (Nat × Waiting 𝕜)}
    (hws : ws = q :: ws') (h : TrCollOK q.2.instr) : pairAt ws = false := by
  rcases h with h | ⟨d, a, z, he, _⟩
  · exact pairAt_false_of_ok hws h
  · subst hws
    simp only [pairAt, List.head?_cons]
    rw [he]

section Tr

variable {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin n → Nat → Width → Prop} {K : Nat → Option Nat}
  {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {S : Nat → Option TSt} {body : Stmt} {W_all : Fin n → List SymGlobalWrite}
  (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
    (S 0).isSome ∧ (∀ s, S 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hnext : ∀ k s s' r, S k = some s → tstep iexec dec s = some (s', r) → S (k + 1) = some s')
  (hend : ∀ k s, S k = some s → tstep iexec dec s = none → s.cont = [] ∨ s.exited = true)
  (hafter : ∀ k s, S k = some s → tstep iexec dec s = none → ∀ k', k < k' → S k' = none)
  (hexc : ∀ k s, S k = some s → s.exited = true → s.cont = [])
  (hinstr : ∀ (i : Fin n) k s gi rest r, S k = some s → s.cont = .instr gi :: rest → iexec s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin n) g b, dec g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin n) k sw, sw ∈ writesAt iexec dec S k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin n), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iexec dec S k)

include hinit hnext hend hafter hexc hinstr hdec hW hWc in
/-- `CTAAuxSound.ofTc` on the trace simulation: the CTA obligation for a kernel with tensor-core
collectives whose threads all follow one trace, from an invariant `P` that can say where each
thread stands by its place in the trace. -/
def CTAAuxSound.ofTrace
    (hn : n % 32 = 0)
    (P : (Fin n → SThread 𝕜) → CTALocal 𝕜 → Prop)
    (hcoll : ∀ ths loc, P ths loc → ∀ i g k, (ths i).cont = .instr g :: k → g.instr.collective?.isSome = true →
      TrCollOK g.instr)
    (huniq : ∀ ths loc, P ths loc → ∀ i j : Fin n, i.val / 32 = j.val / 32 → ∀ g k g' k',
      (ths i).cont = .instr g :: k → (ths j).cont = .instr g' :: k' → g.site = g'.site → g = g')
    (hldm : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (ds : List (Reg B32)) (a : Address B32),
      (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .ldmatrix false ds a →
      ∀ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32))) →
        (∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j)) →
        (∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) →
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ s0, S (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hmma : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (d a b c : List (Reg B32)),
      (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .mmaSync .m16n8k16 .bf16 d a b c false →
      ∃ (xa xb xc : Nat → Nat → 𝕜),
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 8 → (a[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xa (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (b[i / 2]?).bind
          (fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((s.threads t).th.regs.get r)) =
            some (xb (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ i, i < 4 → (c[i]?).bind
          (fun r => FP.ofVal .fp32 ((s.threads t).th.regs.get r)) = some (xc (t.val % 32) i : ExtReal 𝕜)) ∧
        (∀ i : Fin n, i.val / 32 = t₀ / 32 → ∀ s0, S (σ i).1 = some s0 →
          ∀ m, OccIs (envV i) M₀ K g0.site s0.regs.toSymRegs m →
          ∀ j v, ((List.range 4).map fun k =>
            (Val.num .fp32 (↑(mmaAcc xa xb xc (i.val % 32) k) : ExtReal 𝕜) : Val 𝕜))[j]? = some v →
          ∀ u, envV i (tcVar g0.site 6 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32))
    (hshfl : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < n) (g0 : GInstr) (k0 : List Stmt)
      (d : Reg B32) (a : Operand B32) (z : Int),
      (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) →
      (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0 → g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) →
      (∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.instr.collective?.isSome = true → g = g0) ∧
      (∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ []) ∧
      ∀ (hb : t₀ / 32 * 32 < n) (i : Fin n), i.val / 32 = t₀ / 32 → ∀ u, envV i (.warpValue g0.site 0 0) = some u →
        Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, hb⟩).th.eval a) ∧ u.IntFits .w32)
    (hthread_copies : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σ (s.threads i) →
      CopiesOnly s.sh.toCTALocal → s.step? L i = some (.next t' sh') → CopiesOnly sh'.toCTALocal)
    (hthread_sh : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State) (i : Fin n),
      (∀ j, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc j).inv (σ j) (s.threads j)) → P s.threads s.sh.toCTALocal →
      (s.threads i).th.status = .running →
      ∀ gi k, (s.threads i).cont = .instr gi :: k → ShLoadAt L i.val (envV i) gi (s.threads i).th s.sh)
    (hinit_cta : ∀ ths : Fin n → SThread 𝕜, (∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) →
      P ths { shared := Mem.empty, mbar := fun _ => none })
    (hthread_cta : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv σ (s.threads i) → P s.threads s.sh.toCTALocal →
      CopiesOnly s.sh.toCTALocal →
      s.step? L i = some (.next t' sh') → P (upd s.threads i t') sh'.toCTALocal)
    (hbar_cta : ∀ (s : SCTAConfig 𝕜 n) (key : Nat × BarId),
      P s.threads s.sh.toCTALocal → s.barDone L key →
      P (s.releaseBar L key).threads (s.releaseBar L key).sh.toCTALocal)
    (hcluster_cta : ∀ (s : SCTAConfig 𝕜 n),
      P s.threads s.sh.toCTALocal → s.clusterDone → P s.threads s.releaseCluster.sh.toCTALocal)
    (hcopy_cta : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (j src dst size m t : Nat) (g : Option Nat),
      (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      (∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r) →
      s.sh.inflight[j]? = some (.asyncCopy src dst size m t g) → (AsyncOp.asyncCopy src dst size m t g).ready s.sh.inflight →
      P s.threads (afterCopy s.sh j src dst size m).toCTALocal)
    (hwarp_cta : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State)
      (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ths : List (Nat × Thread 𝕜)) (sh' : CTAShared 𝕜),
      (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ i) (s.threads i)) → P s.threads s.sh.toCTALocal →
      group s.laneState t₀ = .ok (some ws) → s.early L ws = false → execWarp L ws s.sh = .ok (ths, sh') →
      sh'.shared = s.sh.shared → sh'.inflight = s.sh.inflight →
      P (fun i => match ths.lookup i.val with
        | some th => { th := th, cont := (s.threads i).cont.tail }
        | none => s.threads i) sh'.toCTALocal) :
    CTAAuxSound L envV M₀ R_env W_all body (fun i => trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i) where
  localInv := CopiesOnly
  init_local := fun op hop => by simp at hop
  ctaInv ths loc := P ths loc ∧ CopiesOnly loc
  thread_local := fun s i σ t' sh' hinv _ hloc hstep => hthread_copies s i σ t' sh' hinv hloc hstep
  thread_sh := fun s σ i hinv hcta _ hrun gi k hc => hthread_sh s σ i hinv hcta.1 hrun gi k hc
  bar_local := fun _ _ hloc _ => hloc
  cluster_local := fun _ hloc _ => hloc
  warp_sound := fun s σ t₀ ws ths sh' hloc hinv hcta hgrp hearly hexec => by
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    obtain ⟨ht0, g0, k0, hc0, _, hcol0, _⟩ := laneState_waiting hl0
    have hok := hcoll s.threads _ hcta.1 ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
    have hn' : t₀ / 32 * 32 + 32 ≤ n := by omega
    have huq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.site = g0.site → g = g0 :=
      fun t htw g k hc hs => huniq s.threads _ hcta.1 t ⟨t₀, ht0⟩ htw g k g0 k0 hc hc0 hs
    have key : (sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight) ∧
        ∃ σ' : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
          (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
            | some th => { th := th, cont := (s.threads i).cont.tail }
            | none => s.threads i)) ∧
          (∀ i sw, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
            (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) := by
      rcases hok with hok | ⟨d, a, z, hg, hz⟩
      · rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
        · obtain ⟨q, p, V, hq, hp, hal, hmb, hv⟩ := ldm_lane_facts hn' hgrp hexec ht0 hc0 hg hlen huq
          have henv := hldm s σ t₀ ws ht0 g0 k0 ds a hinv hcta.1 hgrp hc0 hg q p V hq hp hv
          obtain ⟨hsh, hσ⟩ := warp_sound_ldm_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hlen huq q p V hq hp hal
            hmb hv henv
          subst hsh
          obtain ⟨σ', h1, h2, -⟩ := hσ
          exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
        · obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σ t₀ ws ht0 g0 k0 d a b c hinv hcta.1 hgrp hc0 hg
          obtain ⟨hsh, hσ⟩ := warp_sound_mma_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc
            hA hB hC henv
          subst hsh
          obtain ⟨σ', h1, h2, -⟩ := hσ
          exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
        · obtain ⟨hglob, hshd, hinf, σ', h1, h2, -⟩ := warp_sound_bar_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hgrp hexec ht0 hc0 hg huq
          exact ⟨⟨hglob, hshd, hinf⟩, σ', h1, h2⟩
      · obtain ⟨hcol, hnoex, henv⟩ := hshfl s σ t₀ ws ht0 g0 k0 d a z hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_shfl_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hz
          hcol hnoex (henv (by omega))
        subst hsh
        obtain ⟨σ', h1, h2, -⟩ := hσ
        exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
    obtain ⟨⟨hglob, _, hinf⟩, hσ⟩ := key
    refine ⟨hglob, fun op hop => hloc op ?_, hσ⟩
    show op ∈ s.sh.inflight
    rw [← hinf]; exact hop
  pair_sound := fun s σ t₀ ws sh' _ _ hcta hgrp hpair => by
    exfalso
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    cases hws : ws with
    | nil => rw [hws] at hpair; simp [PtxSem.Semantics.pairEarly] at hpair
    | cons q ws' =>
      have hq := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting hgrp q (by rw [hws]; exact List.mem_cons_self)
      obtain ⟨htq, gq, kq, hcq, _, hcolq, hwq⟩ := laneState_waiting hq
      have hokq := hcoll s.threads _ hcta.1 ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_tr hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  async_sound := fun s σ j op rs sh' hloc hinv hreads hin _ hperf => by
    obtain ⟨src, dst, size, m, t, g, rfl⟩ := hloc op (List.mem_of_getElem? hin)
    rw [performAsync_asyncCopy] at hperf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hperf
    obtain ⟨rfl, rfl⟩ := hperf
    refine ⟨rfl, fun op' hop' => hloc op' (List.mem_of_mem_eraseIdx hop'), σ, fun i => ?_, fun _ _ => Iff.rfl⟩
    rw [setRegs_nil]; exact hinv i
  clc_local := fun s j rank targets mc z sh' hloc hin _ => by
    obtain ⟨_, _, _, _, _, _, h⟩ := hloc _ (List.mem_of_getElem? hin); cases h
  init_cta := fun ths h => ⟨hinit_cta ths h, fun op hop => by simp at hop⟩
  thread_cta := fun s i σ t' sh' hinv hcta hstep =>
    ⟨hthread_cta s i σ t' sh' hinv hcta.1 hcta.2 hstep, hthread_copies s i σ t' sh' hinv hcta.2 hstep⟩
  bar_cta := fun s key hcta hbar => ⟨hbar_cta s key hcta.1 hbar, hcta.2⟩
  cluster_cta := fun s hcta hcl => ⟨hcluster_cta s hcta.1 hcl, hcta.2⟩
  async_cta := fun s σ j op rs sh' hloc hinv hcta hreads hin hready hperf => by
    obtain ⟨src, dst, size, m, t, g, rfl⟩ := hloc op (List.mem_of_getElem? hin)
    rw [performAsync_asyncCopy] at hperf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hperf
    obtain ⟨rfl, rfl⟩ := hperf
    rw [setRegs_nil]
    exact ⟨hcopy_cta s σ j src dst size m t g hinv hcta.1 hreads hin hready,
      fun op' hop' => hloc op' (List.mem_of_mem_eraseIdx hop')⟩
  pair_cta := fun s t₀ ws sh' hcta hgrp hpair => by
    exfalso
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    cases hws : ws with
    | nil => rw [hws] at hpair; simp [PtxSem.Semantics.pairEarly] at hpair
    | cons q ws' =>
      have hq := PtxSem.Symbolic.Reconstruct.FootprintCert.group_mem_waiting hgrp q (by rw [hws]; exact List.mem_cons_self)
      obtain ⟨htq, gq, kq, hcq, _, hcolq, hwq⟩ := laneState_waiting hq
      have hokq := hcoll s.threads _ hcta.1 ⟨q.1, htq⟩ gq kq hcq hcolq
      have hpa : pairAt ws = false := pairAt_false_of_tr hws (by rw [hwq]; exact hokq)
      rw [hws] at hpair hpa
      simp [PtxSem.Semantics.pairEarly, hpa] at hpair
  warp_cta := fun s σ t₀ ws ths sh' hinv hcta hgrp hearly hexec => by
    have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      cases hl : s.laneState t₀ with
      | waiting w => exact ⟨w, rfl⟩
      | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
    obtain ⟨w₀, hl0⟩ := hw0
    obtain ⟨ht0, g0, k0, hc0, _, hcol0, _⟩ := laneState_waiting hl0
    have hok := hcoll s.threads _ hcta.1 ⟨t₀, ht0⟩ g0 k0 hc0 hcol0
    have hn' : t₀ / 32 * 32 + 32 ≤ n := by omega
    have huq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
        g.site = g0.site → g = g0 :=
      fun t htw g k hc hs => huniq s.threads _ hcta.1 t ⟨t₀, ht0⟩ htw g k g0 k0 hc hc0 hs
    have key : (sh'.global = s.sh.global ∧ sh'.shared = s.sh.shared ∧ sh'.inflight = s.sh.inflight) ∧
        ∃ σ' : ∀ i : Fin n, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).State,
          (∀ i, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).inv (σ' i) (match ths.lookup i.val with
            | some th => { th := th, cont := (s.threads i).cont.tail }
            | none => s.threads i)) ∧
          (∀ i sw, (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ' i) sw ↔
            (trSim hinit hnext hend hafter hexc hinstr hdec hW hWc i).execd (σ i) sw) := by
      rcases hok with hok | ⟨d, a, z, hg, hz⟩
      · rcases tcCollOK_cases hok with ⟨ds, a, hg, hlen⟩ | ⟨d, a, b, c, hg, hlen⟩ | ⟨a, b, hg⟩
        · obtain ⟨q, p, V, hq, hp, hal, hmb, hv⟩ := ldm_lane_facts hn' hgrp hexec ht0 hc0 hg hlen huq
          have henv := hldm s σ t₀ ws ht0 g0 k0 ds a hinv hcta.1 hgrp hc0 hg q p V hq hp hv
          obtain ⟨hsh, hσ⟩ := warp_sound_ldm_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hlen huq q p V hq hp hal
            hmb hv henv
          subst hsh
          obtain ⟨σ', h1, h2, -⟩ := hσ
          exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
        · obtain ⟨xa, xb, xc, hA, hB, hC, henv⟩ := hmma s σ t₀ ws ht0 g0 k0 d a b c hinv hcta.1 hgrp hc0 hg
          obtain ⟨hsh, hσ⟩ := warp_sound_mma_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hlen huq xa xb xc
            hA hB hC henv
          subst hsh
          obtain ⟨σ', h1, h2, -⟩ := hσ
          exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
        · obtain ⟨hglob, hshd, hinf, σ', h1, h2, -⟩ := warp_sound_bar_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hgrp hexec ht0 hc0 hg huq
          exact ⟨⟨hglob, hshd, hinf⟩, σ', h1, h2⟩
      · obtain ⟨hcol, hnoex, henv⟩ := hshfl s σ t₀ ws ht0 g0 k0 d a z hinv hcta.1 hgrp hc0 hg
        obtain ⟨hsh, hσ⟩ := warp_sound_shfl_tr hinit hnext hend hafter hexc hinstr hdec hW hWc hinv hn' hgrp hexec ht0 hc0 hg hz
          hcol hnoex (henv (by omega))
        subst hsh
        obtain ⟨σ', h1, h2, -⟩ := hσ
        exact ⟨⟨rfl, rfl, rfl⟩, σ', h1, h2⟩
    obtain ⟨⟨_, hshd, hinf⟩, _⟩ := key
    refine ⟨hwarp_cta s σ t₀ ws ths sh' hinv hcta.1 hgrp hearly hexec hshd hinf, fun op hop => hcta.2 op ?_⟩
    show op ∈ s.sh.inflight
    rw [← hinf]; exact hop
  clc_cta := fun s j rank targets mc z sh' hcta hin _ => by
    obtain ⟨_, _, _, _, _, _, h⟩ := hcta.2 _ (List.mem_of_getElem? hin); cases h

end Tr

end Sol.Tc.SymTc
