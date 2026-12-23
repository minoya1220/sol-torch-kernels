import Sol.StdTheorem
import Sol.StdCheck0
import Sol.StdCheck1
import Sol.StdCheck2
import Sol.StdCheckS

/-!
# The 128-lane row-standard-deviation kernel is correct for one fixed launch

`std128_f32_fixed_launch`: for the launch in `Sol.VarRun` (one CTA of 256 threads, 2 rows of
1024 fp32 values at byte 4096, row stride 1024, output at byte 65536 with stride 1), any finished run
of the kernel writes, for every row `r < 2`, the 4-byte cell `65536 + 4 r` with the value of the
kernel's reduction: lane 0 of team `r`'s final term, evaluated in the valuation that gives each
shuffle the value its source lane sent and each shared load the value the storing lane stored
(`envR2`). Memory more than 8 bytes away from the output's 8 bytes is unchanged.

The reduction goes through shared memory and a `bar.sync`: lane 0 of each warp stores its warp's sum,
and after the barrier each lane loads one of its team's four warp sums. The CTA proof is
`CTAAuxSound.ofShared`.

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv Sol.WarpEnv2

namespace Sol.Std

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem w32_bytes : Width.w32.bytes = 4 := rfl

def c0 {L : Launch 𝕜} (hF : FixedLaunch L) : Fin L.nctaid.size := ⟨0, by rw [nctaid_size hF]; decide⟩

theorem cls_zero {i : Nat} (h : cls i = 0) : i % 128 = 0 := by
  unfold cls at h; split_ifs at h with h1 <;> simp_all

theorem storer_of_cls {i : Nat} (h : cls i ≠ 2) : storer i = true := by
  unfold cls at h; unfold storer
  split_ifs at h with h1 h2 <;> simp_all <;> omega

theorem check_cls (i : Nat) : check (cls i) = true := by
  rcases cls_lt i with h | h | h <;> rw [h]
  · exact check_0
  · exact check_1
  · exact check_2

attribute [local irreducible] stgs stores loads stPairs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem std128_f32_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, wOut.val.evalVal (envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
        Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hwf, hv, hb, ha, hs, h1, hsa, hl, hsh⟩ := stgs_ok
  have hiN : ∀ i : Fin E.ntid, i.val < 256 := fun i => i.isLt
  have hce : ∀ c (i : Fin E.ntid), ConcSound (ceT i.val) (envR2 L M₀ c i) M₀ :=
    fun c i => ceT_sound2 hwf hv hb hF M₀ c i
  have mw := fun {i : Nat} {sw : SymGlobalWrite} (h : sw ∈ (res (cls i)).writes) =>
    mem_writes (h0 := check_0) (h1 := check_1) (h2 := check_2) h
  have main := Sol.pathExecL_grid_finalMem_sh 4 (block := block) (ps := ps) (body := body)
    (fun _ i => DC (cls i.val)) (fun c => Dsh L M₀ c)
    (fun c => envR2 L M₀ c) (fun _ _ => rmR) (fun _ i => decC (cls i.val)) (fun _ i => res (cls i.val))
    hpsE (launchFits hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide)
    body_ok.1 body_ok.2
    (fun c i => envR2_extends hv M₀ c i)
    (fun c i site T h => hshfl_ok hwf ha M₀ c i site T h)
    (fun c i site A h => hldsh_ok hwf ha M₀ c i site A h)
    (fun c i site A V h => by
      unfold DC at h
      split_ifs at h with hk
      · simp at h
      · exact hstsh_ok hwf ha M₀ c i (storer_of_cls hk) site A V h)
    (fun c => hpart_ok hwf ha hsh M₀ c)
    (fun c => hidx_ok hwf ha hsh M₀ c)
    (fun c => hst_ok hwf ha h1 hs hsa hv hb hF M₀ c)
    (fun c => hld_ok hwf ha h1 hs hsa hl hv hb hF M₀ c)
    (fun c i => rmR_sound (hiN i) (hce c i))
    (fun c i => decC_sound (hiN i) (hce c i))
    (fun c i => run_eq (check_cls _))
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i b hb => by rw [(check_facts (check_cls _)).1] at hb; cases hb)
    (fun c i g hg => by rw [(check_facts (check_cls _)).2.1] at hg; cases hg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hR
      obtain ⟨hc1, rfl⟩ := mw hsw
      have haw := wOut_runsAt check_0 (hiN i₁) hc1 (hce c₁ i₁) hrw
      have hb := read_below (check_cls _) (hiN i₂) (by simp [inCls]) (hce c₂ i₂) hR
      rw [wOut_width check_0, w32_bytes]
      refine ⟨Or.inr (by omega), fun y cl hy hov => ?_⟩
      have h8 := hle8 y cl hy
      rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
      omega)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      obtain ⟨hc1, rfl⟩ := mw h₁
      obtain ⟨hc2, rfl⟩ := mw h₂
      have e1 := wOut_runsAt check_0 (hiN i₁) hc1 (hce c₁ i₁) hr₁
      have e2 := wOut_runsAt check_0 (hiN i₂) hc2 (hce c₂ i₂) hr₂
      have m1 := cls_zero hc1
      have m2 := cls_zero hc2
      rw [wOut_width check_0, w32_bytes] at hov
      exact ⟨by omega, rfl⟩)
    (fun c i sw hsw => by obtain ⟨_, rfl⟩ := mw hsw; rw [wOut_width check_0]; decide)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  refine ⟨fun r hr => ?_, fun a ha => hframe a ?_⟩
  · let i0 : Fin E.ntid := ⟨128 * r, by show _ < 256; omega⟩
    have hc0 : cls i0.val = 0 := by
      show cls (128 * r) = 0
      unfold cls; rw [if_pos (by omega)]
    have hmem : wOut ∈ (res (cls i0.val)).writes := by
      rw [hc0, ((check_facts check_0).2.2.2).1]; exact List.mem_singleton_self _
    have hruns := wOut_runs check_0 (hiN i0) hc0 (hce (c0 hF) i0)
    have hdiv : i0.val / 128 = r := by show 128 * r / 128 = r; omega
    rw [hdiv] at hruns
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals (c0 hF) i0 _ _ hmem hruns
    obtain ⟨hc', rfl⟩ := mw hsw'
    have ha' := wOut_runsAt check_0 (hiN i') hc' (hce c' i') hr'
    have hm' := cls_zero hc'
    have hi' : i' = i0 := Fin.ext (by show i'.val = 128 * r; omega)
    have hcc : c' = c0 hF := Fin.ext (by have h1 := nctaid_size hF; have := c'.isLt; show c'.val = 0; omega)
    subst hi' hcc
    refine ⟨v, by rw [hrd, wOut_width check_0], fun u hu => ?_⟩
    have := hag u hu
    rwa [wOut_width check_0] at this
  · intro c i sw b hsw hrb
    obtain ⟨hc, rfl⟩ := mw hsw
    have hb := wOut_runsAt check_0 (hiN i) hc (hce c i) hrb
    have hi2 : i.val / 128 < 2 := by have := hiN i; omega
    rw [wOut_width check_0, w32_bytes]
    refine ⟨by omega, by omega, fun y cl hy hov => ?_⟩
    have h8 := hle8 y cl hy
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

end Sol.Std

#print axioms Sol.Std.std128_f32_fixed_launch
