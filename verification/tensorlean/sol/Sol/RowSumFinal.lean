import Sol.RowSumTheorem
import Sol.RowSumCheckT
import Sol.RowSumCheckF
import Sol.RowSumCheckS

/-!
# The row-sum kernel is correct for one fixed launch

`rowsum_f32_fixed_launch`: for the launch in `Sol.RowSumRun` (one CTA of 256 threads, 8 rows of
256 fp32 values at byte 4096, row stride 256, output at byte 65536 with stride 1), any finished
run of the kernel writes, for every row `r < 8`, the 4-byte cell `65536 + 4 r` with the value of
the kernel's warp reduction: lane 0 of warp `r`'s final term, evaluated in the valuation that
gives each of the five butterfly shuffles the value the partner lane sent (`envR`). Memory more
than 8 bytes away from the output's 32 bytes is unchanged.

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv

namespace Sol.RowSum

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem chk (b : Bool) : check b = true := by cases b; exact check_false; exact check_true

theorem w32_bytes : Width.w32.bytes = 4 := rfl

def c0 {L : Launch 𝕜} (hF : FixedLaunch L) : Fin L.nctaid.size := ⟨0, by rw [nctaid_size hF]; decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rowsum_f32_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 8), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, wOut.val.evalVal (envR L M₀ (c0 hF) ⟨32 * r, by show _ < 256; omega⟩) M₀ = some u →
        Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 32 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  have hiN : ∀ i : Fin E.ntid, i.val < 256 := fun i => i.isLt
  have hce : ∀ c (i : Fin E.ntid), ConcSound (ceT i.val) (envR L M₀ c i) M₀ :=
    fun c i => ceT_sound hF M₀ c i (stageEnvs_extends M₀ stages c i)
  have mw := fun {i : Nat} {sw : SymGlobalWrite} (h : sw ∈ (res (cls i)).writes) =>
    mem_writes (h1 := check_true) (h0 := check_false) h
  have main := Sol.pathExecD_grid_finalMem (block := block) (ps := ps) (body := body) D
    (fun c => envR L M₀ c) (fun _ _ => rmR) (fun _ i => decC (cls i.val)) (fun _ i => res (cls i.val))
    hpsE (launchFits hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide)
    body_ok.1 body_ok.2
    (fun c i => stageEnvs_extends M₀ stages c i)
    (fun c i site T h => stages_shfl M₀ stages_ok.1 _ i site T h)
    (fun _ _ _ _ h => by simp [D] at h)
    (fun _ _ _ _ _ h => by simp [D] at h)
    (fun c => stages_part M₀ stages_ok.1 stages_ok.2 _)
    (fun c i => rmR_sound (hiN i) (hce c i))
    (fun c i => decC_sound _ (hiN i) (inCls_cls _) (hce c i))
    (fun c i => run_eq (chk _))
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i b hb => by rw [(check_facts (chk _)).1] at hb; cases hb)
    (fun c i g hg => by rw [(check_facts (chk _)).2.1] at hg; cases hg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hR
      obtain ⟨hc1, rfl⟩ := mw hsw
      have haw := wOut_runsAt check_true (hiN i₁) hc1 (hce c₁ i₁) hrw
      have hb := read_below (chk _) (hiN i₂) (inCls_cls _) (hce c₂ i₂) hR
      rw [wOut_width check_true, w32_bytes]
      refine ⟨Or.inr (by omega), fun y cl hy hov => ?_⟩
      have h8 := hle8 y cl hy
      rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
      omega)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      obtain ⟨hc1, rfl⟩ := mw h₁
      obtain ⟨hc2, rfl⟩ := mw h₂
      have e1 := wOut_runsAt check_true (hiN i₁) hc1 (hce c₁ i₁) hr₁
      have e2 := wOut_runsAt check_true (hiN i₂) hc2 (hce c₂ i₂) hr₂
      rw [wOut_width check_true, w32_bytes] at hov
      exact ⟨by omega, rfl⟩)
    (fun c i sw hsw => by obtain ⟨_, rfl⟩ := mw hsw; rw [wOut_width check_true]; decide)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  refine ⟨fun r hr => ?_, fun a ha => hframe a ?_⟩
  · let i0 : Fin E.ntid := ⟨32 * r, by show _ < 256; omega⟩
    have hc0 : i0.val % 32 = 0 := by show 32 * r % 32 = 0; omega
    have hcl : cls i0.val = true := by simp [cls, hc0]
    have hmem : wOut ∈ (res (cls i0.val)).writes := by
      rw [hcl, ((check_facts check_true).2.2.2).1]; exact List.mem_singleton_self _
    have hruns := wOut_runs check_true (hiN i0) hc0 (hce (c0 hF) i0)
    have hdiv : i0.val / 32 = r := by show 32 * r / 32 = r; omega
    rw [hdiv] at hruns
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals (c0 hF) i0 _ _ hmem hruns
    obtain ⟨hc', rfl⟩ := mw hsw'
    have ha' := wOut_runsAt check_true (hiN i') hc' (hce c' i') hr'
    have hi' : i' = i0 := Fin.ext (by show i'.val = 32 * r; omega)
    have hcc : c' = c0 hF := Fin.ext (by have h1 := nctaid_size hF; have := c'.isLt; show c'.val = 0; omega)
    subst hi' hcc
    refine ⟨v, by rw [hrd, wOut_width check_true], fun u hu => ?_⟩
    have := hag u hu
    rwa [wOut_width check_true] at this
  · intro c i sw b hsw hrb
    obtain ⟨hc, rfl⟩ := mw hsw
    have hb := wOut_runsAt check_true (hiN i) hc (hce c i) hrb
    have hi8 : i.val / 32 < 8 := by have := hiN i; omega
    rw [wOut_width check_true, w32_bytes]
    refine ⟨by omega, by omega, fun y cl hy hov => ?_⟩
    have h8 := hle8 y cl hy
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

end Sol.RowSum

#print axioms Sol.RowSum.rowsum_f32_fixed_launch
