import Sol.RowSum2Check0
import Sol.RowSum2Check1
import Sol.RowSum2Check2
import Sol.RowSum2CheckS

/-!
# The 128-lane row-sum kernel is correct for one fixed launch

`rowsum128_f32_fixed_launch`: for the launch in `Sol.RowSum2Run` (one CTA of 256 threads, 2 rows of
1024 fp32 values at byte 4096, row stride 1024, output at byte 65536 with stride 1), any finished run
of the kernel writes, for every row `r < 2`, the 4-byte cell `65536 + 4 r` with the value of the
kernel's reduction: lane 0 of team `r`'s final term, evaluated in the valuation that gives each
shuffle the value its source lane sent and each shared load the value the storing lane stored
(`Red128.Kernel.envR2`). Memory more than 8 bytes away from the output's 8 bytes is unchanged.

The reduction goes through shared memory and a `bar.sync`: lane 0 of each warp stores its warp's sum,
and after the barrier each lane loads one of its team's four warp sums. The CTA proof is
`CTAAuxSound.ofShared`.

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.RowSum2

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

theorem rowsum128_f32_fixed_launch (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, (K.out 0).val.evalVal (K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
        Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := K.fixed_launch ok L hF.toK M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => hv r hr 0 (by decide), fun a h => hfr a ?_⟩
  simp only [K, List.mem_singleton, forall_eq, Width.bytes]
  omega

end Sol.RowSum2

#print axioms Sol.RowSum2.rowsum128_f32_fixed_launch
