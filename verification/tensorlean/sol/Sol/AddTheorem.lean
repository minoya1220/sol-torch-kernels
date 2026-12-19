import Sol.AddCheck
import Sol.PathGrid

/-!
# The add kernel is correct for one fixed launch

`add_bf16_fixed_launch`: for the launch in `Sol.AddConc` (one CTA of 256 threads, two rows of 16
bf16 elements, `a`/`b`/`out` at 4096/8192/12288), any finished run of the kernel leaves every
output cell equal to the spec `specVal` (each element `add.rn.bf16` of the two inputs at the same
row and column) and leaves memory away from the output unchanged.

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.AddConc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)), writes := [] }

/-- The launch the theorem is about. -/
structure FixedLaunch (L : Launch 𝕜) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨1, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  param : ∀ off w z, pval off w = some z → MemRead.load L.param off w = some (.int z)

def emptyRes : PureExecResult := ⟨{}, [], [], [], [], false⟩

def res (n : Nat) : PureExecResult := (run n).getD emptyRes

theorem run_eq {n : Nat} (hn : n < 256) : run n = some (res n) := by
  have h := check_all n hn
  unfold check at h
  unfold res
  cases hr : run n with
  | none => rw [hr] at h; cases h
  | some r => rfl

theorem res_facts {n : Nat} (hn : n < 256) :
    (res n).writes = specWrites n ∧ (∀ r ∈ (res n).reads, readOk r = true) ∧
    (∀ b ∈ (res n).stvBases, stvOk b = true) ∧ (res n).iteGuards = [] := by
  have h := check_all n hn
  unfold check at h
  rw [run_eq hn] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  exact ⟨eq_of_wsEq h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem mem_writes {n : Nat} (hn : n < 256) {sw : SymGlobalWrite} (h : sw ∈ (res n).writes) :
    n < 4 ∧ ∃ j < 4, sw = specWrite n j := by
  rw [(res_facts hn).1] at h
  unfold specWrites at h
  split_ifs at h with h4
  · simp only [List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨h4, j, hj, rfl⟩
  · cases h

theorem specWrite_runsAt {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i j a : Nat}
    (h : (specWrite i j).RunsAt envV M₀ a) : a = outAddr (i / 2) (4 * (i % 2) + j) := by
  obtain ⟨_, ha, _⟩ := h
  simp only [specWrite, SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at ha
  exact_mod_cast ha.symm

theorem specWrite_width (i j : Nat) : (specWrite i j).width = .w32 := rfl

theorem paramsOk : (E.params.all fun p => match pval p.1 p.2 with
    | some z => decide (0 ≤ z ∧ z < 2 ^ p.2.bits) | none => false) = true := by decide

theorem launchFits {L : Launch 𝕜} (hF : FixedLaunch L) : E.LaunchFits block L := by
  refine ⟨hF.ntid, rfl, by rw [hF.nctaid]; decide, by rw [hF.nctaid]; decide,
    by rw [hF.nctaid]; decide, fun p hp => Or.inl ?_⟩
  have h := List.all_eq_true.mp paramsOk p hp
  cases hv : pval p.1 p.2 with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv] at h
    have hz := of_decide_eq_true h
    have hload := hF.param p.1 p.2 z hv
    have hint : MemRead.intAt? L.param p.1 p.2 = some z := by
      simp [MemRead.intAt?, hload]
    refine ⟨by simp [ParamFits, hint], ?_, ?_⟩ <;> simp only [paramInt, hint, Option.getD_some]
    · exact hz.1
    · exact hz.2

theorem ce_sound {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : ConcSound (ce i.val) (gridEnvV L E.ntid c i) M₀ := by
  have hc : c.val = 0 := by
    have h1 : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl
    have := c.isLt; omega
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ce] at h⟩
  unfold ce at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp [gridEnvV, threadEnv, Dim3.pos, hF.nctaid, hc])
    | (simp only [gridEnvV, threadEnv]; exact hF.param _ _ _ h)

theorem w32_bytes : Width.w32.bytes = 4 := rfl

theorem nctaid_size {L : Launch 𝕜} (hF : FixedLaunch L) : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl

/-- **The add kernel for the fixed launch.** Every output cell `(r, k)` (elements `2k`, `2k+1` of
row `r`) ends holding the spec's value; every byte at least 8 bytes away from the output region
`[12288, 12352)` is unchanged. -/
theorem add_bf16_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.AddBf16.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r k : Nat) (hr : r < 2) (hk : k < 8), ∃ v,
      g_f.global.rd (outAddr r k) = some ⟨.w32, v⟩ ∧
      ∀ u, (specVal r k).evalVal
          (gridEnvV L E.ntid ⟨0, by rw [nctaid_size hF]; decide⟩ ⟨2 * r + k / 4, by show _ < 256; omega⟩) M₀ = some u →
        Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ oBase ∨ oBase + 64 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  have hE : E.ntid = 256 := rfl
  have hiN : ∀ i : Fin E.ntid, i.val < 256 := fun i => i.isLt
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := Sol.AddBf16.body)
    (fun _ i => concTerm (ce i.val)) (fun _ _ => dec) (fun _ i => res i.val)
    (paramSpecsValid_of_check (by decide)) (launchFits hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun c i => regMapSound_concTerm (ce_sound hF M₀ c i))
    (fun c i g b h => by
      unfold dec at h
      split at h <;> cases h <;> simp [SymTerm.evalVal])
    (fun c i => run_eq (hiN i))
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i b hb p hp hp64 j hj => by
      have hok := (res_facts (hiN i)).2.2.1 b hb
      unfold stvOk at hok
      split at hok
      · rename_i p0 hp0
        rw [hp0] at hp
        simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hp
        have h2 := of_decide_eq_true hok
        have hjb : (j : ℤ) * b.width.bytes ≤ b.len * b.width.bytes :=
          Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
        have : ((p + j * b.width.bytes : Nat) : ℤ) < 2 ^ 64 := by push_cast; rw [← hp]; linarith
        exact_mod_cast this
      · cases hok)
    (fun c i g hg => by rw [(res_facts (hiN i)).2.2.2] at hg; cases hg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hR
      obtain ⟨_, j, _, rfl⟩ := mem_writes (hiN i₁) hsw
      have haw := specWrite_runsAt hrw
      obtain ⟨sr, hsr, _, hra, hrw', _⟩ := hR
      have hok := (res_facts (hiN i₂)).2.1 sr hsr
      unfold readOk at hok
      split at hok
      · rename_i a0 ha0
        rw [ha0] at hra
        simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hra
        have h2 := of_decide_eq_true hok
        rw [hrw'] at h2
        have hb : a_r + w_r.bytes + 8 ≤ oBase := by
          have : ((a_r + w_r.bytes + 8 : Nat) : ℤ) ≤ oBase := by push_cast; rw [← hra]; exact h2.2
          exact_mod_cast this
        have hlo : oBase ≤ a_w := by rw [haw]; unfold outAddr; omega
        refine ⟨Or.inr (by omega), fun y cl hy hov => ?_⟩
        have h8 := hle8 y cl hy
        rw [Mem.overlaps_iff, Mem.overlaps_iff, specWrite_width, w32_bytes] at hov
        omega
      · cases hok)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      obtain ⟨_, j₁, _, rfl⟩ := mem_writes (hiN i₁) h₁
      obtain ⟨_, j₂, _, rfl⟩ := mem_writes (hiN i₂) h₂
      have hal₁ := hr₁.2.2
      have hal₂ := hr₂.2.2
      simp only [specWrite_width, w32_bytes] at hov hal₁ hal₂
      exact ⟨by omega, rfl⟩)
    (fun c i sw hsw => by
      obtain ⟨_, j, _, rfl⟩ := mem_writes (hiN i) hsw
      simp [specWrite_width, Width.bytes])
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  refine ⟨fun r k hr hk => ?_, fun a ha => hframe a ?_⟩
  · let c0 : Fin L.nctaid.size := ⟨0, by rw [nctaid_size hF]; decide⟩
    let i0 : Fin E.ntid := ⟨2 * r + k / 4, by show _ < 256; omega⟩
    have hidx : (2 * r + k / 4) / 2 = r ∧ 4 * ((2 * r + k / 4) % 2) + k % 4 = k := by omega
    have hmem : specWrite (2 * r + k / 4) (k % 4) ∈ (res i0.val).writes := by
      rw [(res_facts (hiN i0)).1]
      unfold specWrites
      rw [if_pos (show i0.val < 4 by show 2 * r + k / 4 < 4; omega)]
      exact List.mem_map.mpr ⟨k % 4, List.mem_range.mpr (by omega), rfl⟩
    have hruns : (specWrite (2 * r + k / 4) (k % 4)).RunsAt (gridEnvV L E.ntid c0 i0) M₀ (outAddr r k) := by
      refine ⟨by simp [specWrite, SymTerm.evalVal], ?_, ?_⟩
      · simp only [specWrite, SymTerm.evalVal, hidx.1, hidx.2]
      · simp only [specWrite_width, Width.bytes, outAddr, oBase]; omega
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals c0 i0 _ _ hmem hruns
    obtain ⟨hi4, j', hj', rfl⟩ := mem_writes (hiN i') hsw'
    have ha' := specWrite_runsAt hr'
    have hi' : i'.val = 2 * r + k / 4 ∧ j' = k % 4 := by unfold outAddr at ha'; omega
    have hc' : c' = c0 := Fin.ext (by have h1 := nctaid_size hF; have := c'.isLt; show c'.val = 0; omega)
    have hi'' : i' = i0 := Fin.ext hi'.1
    subst hc' hi''
    refine ⟨v, by rw [hrd, specWrite_width], fun u hu => ?_⟩
    have := hag u
    rw [hi'.2] at this
    have hidx' : i0.val / 2 = r ∧ 4 * (i0.val % 2) + k % 4 = k := hidx
    simp only [specWrite, hidx'.1, hidx'.2] at this
    exact this hu
  · intro c i sw b hsw hrb
    obtain ⟨_, j, _, rfl⟩ := mem_writes (hiN i) hsw
    have hb := specWrite_runsAt hrb
    have hb1 : oBase ≤ b ∧ b + 4 ≤ oBase + 64 := by
      rw [hb]; unfold outAddr; have := (mem_writes (hiN i) hsw).1; omega
    rw [specWrite_width, w32_bytes]
    refine ⟨by omega, by omega, fun y cl hy hov => ?_⟩
    have h8 := hle8 y cl hy
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

end Sol.AddConc

#print axioms Sol.AddConc.add_bf16_fixed_launch
