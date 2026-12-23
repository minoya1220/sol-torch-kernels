import Sol.MXTheorem
import Sol.MXCheck0
import Sol.MXCheck1
import Sol.MXCheck2
import Sol.MXCheckS

/-!
# The 128-lane row maximum-with-index kernel is correct for one fixed launch

`max128_f32_fixed_launch`: for the launch in `Sol.MXRun` (one CTA of 256 threads, 2 rows of 1024
fp32 values at byte 4096, row stride 1024, the maximum at byte 65536 with stride 1 and its int64
index at byte 69632 with stride 1), any finished run of the kernel writes, for every row `r < 2`, the
4-byte cell `65536 + 4 r` and the 8-byte cell `69632 + 8 r` with the values of lane 0 of team `r`'s
two final terms (`wA`, `wB`), evaluated in the valuation that gives each shuffle the value its source
lane sent, each shared load the value the storing lane stored, and each named running value
(`Sol.letRep`) the value of its term (`envR2`). Memory more than 8 bytes away from both outputs is
unchanged.

Each lane keeps a value and an index per slot; each step compares the values (NaN wins, ties go to
the lower index) and the indices as integers. The team combines its lanes with butterfly shuffles
and its four warps through shared memory and a `bar.sync` (`CTAAuxSound.ofShared`).

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv Sol.WarpEnv2

namespace Sol.MX

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem w32_bytes : Width.w32.bytes = 4 := rfl
theorem w64_bytes : Width.w64.bytes = 8 := rfl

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

/-- Each write of a lane is one of the two output writes. -/
theorem write_info {i : Nat} {sw : SymGlobalWrite} (hsw : sw ∈ (res (cls i)).writes) :
    cls i = 0 ∧ ∃ base ww, ((base = outBase ∧ ww = .w32) ∨ (base = outBase2 ∧ ww = .w64)) ∧
      writeOk base ww sw = true := by
  obtain ⟨hc, h | h⟩ := mem_writes (h0 := check_0) (h1 := check_1) (h2 := check_2) hsw
  · exact ⟨hc, outBase, .w32, Or.inl ⟨rfl, rfl⟩, h ▸ wA_ok check_0⟩
  · exact ⟨hc, outBase2, .w64, Or.inr ⟨rfl, rfl⟩, h ▸ wB_ok check_0⟩

theorem base_unique {b₁ b₂ : Nat} {w₁ w₂ : Width} {w : SymGlobalWrite} (h₁ : writeOk b₁ w₁ w = true)
    (h₂ : writeOk b₂ w₂ w = true) : b₁ = b₂ := by
  have e1 := (w_at h₁ (j := 0) (by decide) (by decide)).2
  have e2 := (w_at h₂ (j := 0) (by decide) (by decide)).2
  rw [e1] at e2
  simp only [Option.some.injEq, Nat.zero_div, Nat.mul_zero, Nat.add_zero, Nat.cast_inj] at e2
  exact e2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem max128_f32_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2),
      (∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
        ∀ u, wA.val.evalVal (envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
          Val.Agree .w32 u v) ∧
      (∃ v, g_f.global.rd (outBase2 + 8 * r) = some ⟨.w64, v⟩ ∧
        ∀ u, wB.val.evalVal (envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
          Val.Agree .w64 u v)) ∧
    (∀ a : Nat, (a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a) → (a + 8 ≤ outBase2 ∨ outBase2 + 16 + 8 ≤ a) →
      g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hwf, hv, hb, ha, hs, h1, hsa, hl, hsh⟩ := stgs_ok
  have hiN : ∀ i : Fin E.ntid, i.val < 256 := fun i => i.isLt
  have hce : ∀ c (i : Fin E.ntid), ConcSound (ceT i.val) (envR2 L M₀ c i) M₀ :=
    fun c i => ceT_sound2 hwf hv hb hF M₀ c i
  have main := Sol.pathExecL_grid_finalMem_sh 4 (block := block) (ps := ps) (body := body)
    (fun _ i => DC (cls i.val)) (fun c => Dsh L M₀ c)
    (fun c => envR2 L M₀ c) (fun _ _ => rmL) (fun _ i => decC (cls i.val)) (fun _ i => res (cls i.val))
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
    (fun c i => rmL_sound hwf ha M₀ c i (hce c i))
    (fun c i => decC_sound (hiN i) (hce c i))
    (fun c i => run_eq (check_cls _))
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i b hb => by rw [(check_facts (check_cls _)).1] at hb; cases hb)
    (fun c i g hg => by rw [(check_facts (check_cls _)).2.1] at hg; cases hg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hR
      obtain ⟨hc1, base, ww, hbase, hok⟩ := write_info hsw
      have haw := w_runsAt hok (hiN i₁) hc1 (hce c₁ i₁) hrw
      have hb := read_below (check_cls _) (hiN i₂) (by simp [inCls]) (hce c₂ i₂) hR
      rw [w_width hok]
      rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (try simp only [w32_bytes, w64_bytes] at haw ⊢) <;>
      · refine ⟨Or.inr (by simp only [outBase, outBase2] at *; omega), fun y cl hy hov => ?_⟩
        have h8 := hle8 y cl hy
        rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
        simp only [outBase, outBase2] at *
        omega)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      obtain ⟨hc1, b₁, w₁, hb₁, hok₁⟩ := write_info h₁
      obtain ⟨hc2, b₂, w₂, hb₂, hok₂⟩ := write_info h₂
      have e1 := w_runsAt hok₁ (hiN i₁) hc1 (hce c₁ i₁) hr₁
      have e2 := w_runsAt hok₂ (hiN i₂) hc2 (hce c₂ i₂) hr₂
      have m1 := cls_zero hc1
      have m2 := cls_zero hc2
      have := hiN i₁
      have := hiN i₂
      rw [w_width hok₁, w_width hok₂] at hov ⊢
      simp only [outBase, outBase2] at hb₁ hb₂
      rcases hb₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (try simp only [w32_bytes, w64_bytes] at e1 e2 hov ⊢) <;> first | exact ⟨by omega, trivial⟩ | exact ⟨by omega, rfl⟩ | (exfalso; omega))
    (fun c i sw hsw => by
      obtain ⟨_, base, ww, hbase, hok⟩ := write_info hsw
      rw [w_width hok]
      rcases hbase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  have out : ∀ (r : Nat) (hr : r < 2) (base : Nat) (ww : Width) (w : SymGlobalWrite),
      ((base = outBase ∧ ww = .w32) ∨ (base = outBase2 ∧ ww = .w64)) →
      writeOk base ww w = true → w ∈ (res 0).writes →
      ∃ v, g_f.global.rd (base + ww.bytes * r) = some ⟨ww, v⟩ ∧
        ∀ u, w.val.evalVal (envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
          Val.Agree ww u v := by
    intro r hr base ww w hbase hok hmem0
    let i0 : Fin E.ntid := ⟨128 * r, by show _ < 256; omega⟩
    have hc0 : cls i0.val = 0 := by
      show cls (128 * r) = 0
      unfold cls; rw [if_pos (by omega)]
    have hmem : w ∈ (res (cls i0.val)).writes := by rw [hc0]; exact hmem0
    have hb4 : base % ww.bytes = 0 := by rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hruns := w_runs hok hb4 (hiN i0) hc0 (hce (c0 hF) i0)
    have hdiv : i0.val / 128 = r := by show 128 * r / 128 = r; omega
    rw [hdiv] at hruns
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals (c0 hF) i0 _ _ hmem hruns
    obtain ⟨hc', b', ww', hb', hok'⟩ := write_info hsw'
    have ha' := w_runsAt hok' (hiN i') hc' (hce c' i') hr'
    have hm' := cls_zero hc'
    have := hiN i'
    have hbb : b' = base ∧ ww' = ww := by
      simp only [outBase, outBase2] at hb' hbase
      rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (try simp only [w32_bytes, w64_bytes] at ha') <;> first | exact ⟨rfl, rfl⟩ | omega
    obtain ⟨rfl, rfl⟩ := hbb
    have hi' : i' = i0 := Fin.ext (by
      show i'.val = 128 * r
      have hpos : 0 < ww'.bytes := by rcases hbase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have := Nat.eq_of_mul_eq_mul_left hpos (by omega : ww'.bytes * (i'.val / 128) = ww'.bytes * r)
      omega)
    have hcc : c' = c0 hF := Fin.ext (by have h1 := nctaid_size hF; have := c'.isLt; show c'.val = 0; omega)
    subst hi' hcc
    have hsame : sw' = w := by
      have hm := (check_facts check_0).2.2.2.1
      rw [hc', hm] at hsw'
      rw [hm] at hmem0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw' hmem0
      rcases hsw' with rfl | rfl <;> rcases hmem0 with rfl | rfl
      · rfl
      · have e1 := base_unique hok' (wA_ok check_0)
        have e2 := base_unique hok (wB_ok check_0)
        exact absurd (e1.symm.trans e2) (by decide)
      · have e1 := base_unique hok' (wB_ok check_0)
        have e2 := base_unique hok (wA_ok check_0)
        exact absurd (e1.symm.trans e2) (by decide)
      · rfl
    subst hsame
    refine ⟨v, by rw [hrd, w_width hok], fun u hu => ?_⟩
    have := hag u hu
    rwa [w_width hok] at this
  have hm0 := (check_facts check_0).2.2.2.1
  refine ⟨fun r hr => ⟨out r hr outBase .w32 wA (Or.inl ⟨rfl, rfl⟩) (wA_ok check_0) (by rw [hm0]; simp),
    out r hr outBase2 .w64 wB (Or.inr ⟨rfl, rfl⟩) (wB_ok check_0) (by rw [hm0]; simp)⟩,
    fun a ha ha2 => hframe a ?_⟩
  intro c i sw b hsw hrb
  obtain ⟨hc, base, ww, hbase, hok⟩ := write_info hsw
  have hb := w_runsAt hok (hiN i) hc (hce c i) hrb
  have hi2 : i.val / 128 < 2 := by have := hiN i; omega
  rw [w_width hok]
  simp only [outBase, outBase2] at *
  rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (try simp only [w32_bytes, w64_bytes] at hb ⊢) <;>
  · refine ⟨by omega, by omega, fun y cl hy hov => ?_⟩
    have h8 := hle8 y cl hy
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

end Sol.MX

#print axioms Sol.MX.max128_f32_fixed_launch
