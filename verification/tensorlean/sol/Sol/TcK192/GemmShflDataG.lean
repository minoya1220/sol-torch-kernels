import Sol.TcK192.GemmLdmDataG
import Sol.TcK192.GemmShflTabG
import Reconstruct.FootprintCertExt

/-! # The shuffle data fact

The GEMM's one shuffle broadcasts 0 within each warp: at it every lane of the warp waits at it and
none has exited (all threads are before the first barrier), and lane 0's operand reads as 0, the
valuation's value of the shuffle's result (`shfl_data`). -/

namespace Sol.TcK192.GemmEnvG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG
  Sol.TcK192.GemmInvG Sol.TcK192.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.WarpBfly (laneState_waiting)
open PtxSem.Symbolic.Reconstruct.FootprintCert (group_mem_waiting group_shfl_fullMask)
open PtxSem.Symbolic.Reconstruct.FootprintCertExt (group_mem_sync_pairs)
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem shfl_pos {k : Nat} (hk : k < 2698) (h : (tabAt k).1.1 = shflSite + 1) : k < 312 := by
  have go : ∀ a b, shflPosR a b = true → a ≤ k → k < b → k < 312 := by
    intro a b hr h1 h2
    have := List.all_eq_true.mp hr k (Sol.TcK192.GemmAddrG.mem_drop_range h1 h2)
    simp only [h, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
    exact this
  by_cases h1 : k < 1100
  · exact go 0 1100 shflPos_0 (by omega) h1
  by_cases h2 : k < 2200
  · exact go 1100 2200 shflPos_1 (by omega) h2
  · exact go 2200 2698 shflPos_2 (by omega) hk

theorem shfl_site {g : GInstr} (hm : g ∈ flat body) (hs : isShfl g.instr = true) : g.site = shflSite := by
  have := List.all_eq_true.mp shflSiteOK_ok g hm
  simp only [hs, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem pairs_shfl {i : Instr} {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c m : Operand B32}
    (h : i.pairs (.shfl mode d p a b c m) = true) : isShfl i = true := by
  cases i <;> simp_all [Instr.pairs, isShfl]

section Shfl
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop}

set_option maxRecDepth 20000 in
/-- The shuffle data fact. -/
theorem shfl_data
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmS k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV Lg M₀ c i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr)
    (k0 : List Stmt) (d : Reg B32) (a : Operand B32) (z : Int)
    (hP : PInv L (envV Lg M₀ c) M₀ W_all (fun o q => srcN (aOf Lg c) o.val q) (fun o q => dstN o.val q) s.threads
      s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0) (hg : g0.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z)) :
    (∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.instr.collective?.isSome = true → g = g0) ∧
    (∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ []) ∧
    ∀ (hb : t₀ / 32 * 32 < 128) (i : Fin 128), i.val / 32 = t₀ / 32 → ∀ u, envV Lg M₀ c i (.warpValue g0.site 0 0) = some u →
      Val.Agree .w32 u ((s.threads ⟨t₀ / 32 * 32, hb⟩).th.eval a) ∧ u.IntFits .w32 := by
  have hP' := hP
  obtain ⟨ks, δ, pph, hG⟩ := hP'
  -- the shuffle's site and the phase
  have hcol0 : g0.instr.collective?.isSome = true := by rw [hg]; rfl
  obtain ⟨st₀, hS₀, hcont₀, -, -, -, -⟩ := tinv_at hG ⟨t₀, ht0⟩ hc0
  have hsc₀ : st₀.cont = .instr g0 :: k0 := by rw [← hcont₀, hc0]
  obtain ⟨hk₀, htab₀, hmem₀, -⟩ := head_info hS₀ hsc₀
  have hsite : g0.site = shflSite := shfl_site hmem₀ (by rw [hg]; rfl)
  have hk312 : ks ⟨t₀, ht0⟩ < 312 := shfl_pos hk₀ (by rw [htab₀, hsite])
  have hw0 : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
    cases hl : s.laneState t₀ with
    | waiting w => exact ⟨w, rfl⟩
    | _ => rw [group_of_not_waiting _ _ (by intro w hw; rw [hl] at hw; cases hw)] at hgrp; cases hgrp
  obtain ⟨w₀, hl0⟩ := hw0
  obtain ⟨_, g', k', hc', hrun₀, _, hw₀⟩ := laneState_waiting hl0
  rw [hc0] at hc'
  injection hc' with h1 h2
  injection h1 with h3
  subst h3; subst h2
  have hp0 : pph = 0 := by
    rcases hG.stand ⟨t₀, ht0⟩ with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · rw [← hph]; exact Sol.TcK192.GemmThreadG.ph_small (by omega)
    · rw [hrun₀] at hbar; cases hbar
  subst hp0
  -- no lane of the warp has exited, and each has an instruction left
  have hnoex : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.status ≠ .exited ∧ (s.threads t).cont ≠ [] := by
    intro t _
    have hb0 : barsL.getD 0 0 = 312 := rfl
    have hkt : ks t ≤ 313 := by
      rcases hG.stand t with ⟨-, hle, -⟩ | ⟨-, hk, -⟩
      · have := hle (by omega); omega
      · omega
    refine ⟨fun hex => ?_, fun hnil => ?_⟩
    · rcases hG.stand t with ⟨-, hle, hst⟩ | ⟨-, -, hbar⟩
      · rcases hst with h | ⟨hend, -⟩
        · rw [h] at hex; cases hex
        · simp only [endPos] at hend; omega
      · rw [hbar] at hex; cases hex
    · rcases hG.pos t with ⟨-, h0⟩ | ⟨s1, hS1, hcont1, -, -, -, -⟩
      · rw [hnil] at h0; cases h0
      · exact Sol.TcK192.GemmThreadG.gemmS_ne_nil hS1 (by omega) (hcont1 ▸ hnil)
  -- every lane of the warp waits at the shuffle
  have hsh : w₀.instr = .shfl .idx d none a (.imm 0) (.imm 31) (.imm z) := by rw [hw₀, hg]
  have hz : z % 2 ^ 32 = 2 ^ 32 - 1 := by
    rcases cta_coll L (envV Lg M₀ c) M₀ W_all _ _ hP ⟨t₀, ht0⟩ g0 k0 hc0 hcol0 with hok | ⟨d', a', z', hg', hz'⟩
    · rcases tcCollOK_cases hok with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ <;> rw [hg] at h <;> cases h
    · rw [hg] at hg'; cases hg'; exact hz'
  have hmask : w₀.mask = some (2 ^ 32 - 1) := by
    rw [hw₀]
    simp only [Waiting.mask, hg, Thread.int?, Thread.eval, Width.bits, Option.map_some]
    rw [hz]; rfl
  have hnoex' : ∀ l < 32, s.laneState (t₀ / 32 * 32 + l) ≠ .exited := by
    intro l hl
    have ht : t₀ / 32 * 32 + l < 128 := by omega
    obtain ⟨hne, hcne⟩ := hnoex ⟨_, ht⟩ (by simp; omega)
    unfold SCTAConfig.laneState
    rw [dif_pos ht]
    simp only
    rw [if_neg (by
      rintro (h | h)
      · exact hne h
      · exact hcne (List.isEmpty_iff.mp h))]
    split <;> (try split) <;> simp
  have hall' := group_shfl_fullMask hgrp hl0 hsh hmask PtxSem.Symbolic.Reconstruct.WarpBfly.testBit_full hnoex'
  have hcol0' : w₀.instr.collective? = some false := by rw [hsh]; rfl
  have hpairs := group_mem_sync_pairs hgrp hl0 hcol0'
  have hcol : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.instr.collective?.isSome = true → g = g0 := by
    intro t ht g k hc hcl
    obtain ⟨w, hw⟩ := hall' (t.val % 32) (Nat.mod_lt _ (by omega))
    have heq : t₀ / 32 * 32 + t.val % 32 = t.val := by omega
    rw [heq] at hw
    have hlt := group_mem_waiting hgrp _ hw
    obtain ⟨ht', g'', k'', hc'', -, -, hw'⟩ := laneState_waiting hlt
    have hfin : (⟨t.val, ht'⟩ : Fin 128) = t := Fin.ext rfl
    rw [hfin, hc] at hc''
    injection hc'' with h1 h2
    injection h1 with h3
    subst h3
    have hpw := hpairs _ hw
    rw [hsh] at hpw
    have hwi : w.instr = g.instr := by simp only at hw'; rw [hw']
    rw [hwi] at hpw
    have hsg : isShfl g.instr = true := pairs_shfl hpw
    obtain ⟨st1, hS1, hcont1, -, -, -, -⟩ := tinv_at hG t hc
    obtain ⟨-, -, hmem1, -⟩ := head_info hS1 (by rw [← hcont1, hc])
    exact cta_uniq L (envV Lg M₀ c) M₀ W_all _ _ hP t ⟨t₀, ht0⟩ g k g0 k0 hc hc0
      (by rw [shfl_site hmem1 hsg, hsite])
  refine ⟨hcol, hnoex, fun hb i _ u hu => ?_⟩
  -- lane 0's operand reads as 0
  set tb : Fin 128 := ⟨t₀ / 32 * 32, hb⟩ with htb
  have hbw : tb.val / 32 = t₀ / 32 := by simp only [htb]; omega
  obtain ⟨w, hw⟩ := hall' 0 (by omega)
  simp only [Nat.add_zero] at hw
  obtain ⟨htb', gb, kb, hcb, -, hclb, -⟩ := laneState_waiting (group_mem_waiting hgrp _ hw)
  have hfin : (⟨t₀ / 32 * 32, htb'⟩ : Fin 128) = tb := Fin.ext rfl
  rw [hfin] at hcb
  have hgb := hcol tb hbw gb kb hcb hclb
  subst hgb
  obtain ⟨st1, hS1, hcont1, hr1, hb1, -, -⟩ := tinv_at hG tb hcb
  have hsc1 : st1.cont = .instr gb :: kb := by rw [← hcont1, hcb]
  have hnb : ∀ tgt, gb.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r1, hie⟩ := iex_some hS1 hsc1 hnb
  obtain ⟨-, -, -, hsrc, -⟩ := symStmtT_shfl_inv (hinstr tb _ st1 gb kb r1 hS1 hsc1 hie) hg
  rw [hsite, envV_shflOp] at hsrc
  rw [hsite, envV_shfl, Option.some.injEq] at hu
  subst hu
  obtain ⟨hag, hfit⟩ := (SymRegs.DescribesVal.opnd hr1 hb1 a).direct _ hsrc
  exact ⟨hag, hfit⟩
end Shfl

end Sol.TcK192.GemmEnvG
