import Sol.MNCheck0
import Sol.MNCheck1
import Sol.MNCheck2
import Sol.MNCheckS

/-!
# The 128-lane row minimum-with-index kernel is correct for one fixed launch

`min128_f32_fixed_launch`: for the launch in `Sol.MNRun` (one CTA of 256 threads, 2 rows of 1024
fp32 values at byte 4096, row stride 1024, the minimum at byte 65536 with stride 1 and its int64
index at byte 69632 with stride 1), any finished run of the kernel writes, for every row `r < 2`, the
4-byte cell `65536 + 4 r` and the 8-byte cell `69632 + 8 r` with the values of lane 0 of team `r`'s
two final terms (`wA`, `wB`), evaluated in the valuation that gives each shuffle the value its source
lane sent, each shared load the value the storing lane stored, and each named running value
(`Sol.letRep`) the value of its term (`Red128.Kernel.envR2`). Memory more than 8 bytes away from both outputs is
unchanged.

Each lane keeps a value and an index per slot; each step compares the values (NaN wins, ties go to
the lower index) and the indices as integers. The team combines its lanes with butterfly shuffles
and its four warps through shared memory and a `bar.sync` (`CTAAuxSound.ofShared`).

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.MN

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem ok : K.Ok where
  steps := stgs_ok
  body := body_ok
  check_0 := check_0
  check_1 := check_1
  check_2 := check_2
  ps := paramSpecsValid_of_check (by decide)
  params := by decide
  outs := by decide

theorem min128_f32_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2),
      (∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
        ∀ u, (K.out 0).val.evalVal (K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
          Val.Agree .w32 u v) ∧
      (∃ v, g_f.global.rd (outBase2 + 8 * r) = some ⟨.w64, v⟩ ∧
        ∀ u, (K.out 1).val.evalVal (K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
          Val.Agree .w64 u v)) ∧
    (∀ a : Nat, (a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a) → (a + 8 ≤ outBase2 ∨ outBase2 + 16 + 8 ≤ a) →
      g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := K.fixed_launch ok L hF.toK M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ⟨hv r hr 0 (by decide), hv r hr 1 (by decide)⟩, fun a h₁ h₂ => hfr a ?_⟩
  simp only [K, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Width.bytes]
  exact ⟨by omega, by omega⟩

end Sol.MN

#print axioms Sol.MN.min128_f32_fixed_launch
