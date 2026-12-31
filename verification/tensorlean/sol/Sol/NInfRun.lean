import Sol.Red128Sound
import Reconstruct.StmtElab

/-!
# The 128-lane infinity norm (`norm_inf`) on one fixed launch: the per-thread runs

The fp32 infinity norm with a 128-lane team per row (the reduction builder with a NaN-propagating
max as the combine and `abs` on each element; each lane's loop runs twice, so the runs use `Sol.pathExecL`; this file is
`RowSum2Run` with that change): each lane takes the max of the absolute values of its part, a warp reduction of five
butterfly shuffles, lane 0 of each warp stores its warp's sum in shared memory, `bar.sync`, each lane
loads one of its team's four warp sums, and two more butterfly shuffles combine them. The shared
base comes from a lane-0 broadcast (`shfl.sync.idx`).

The launch is one CTA of 256 threads, 2 rows of 1024 fp32 values at byte 4096, row stride 1024, output at byte 65536 with stride 1. `K` gives this kernel to the shared proof (`Sol.Red128Run`,
`Sol.Red128Sound`), and `FixedLaunch` is the launch assumption.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend

namespace Sol.NInf

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def body : Stmt := stmt_of% (include_str "red128_norm_inf.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true), (28, .w32, true)]

def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096
  | 8, .w64 => some 65536
  | 16, .w32 => some 2
  | 20, .w32 => some 1024
  | 24, .w32 => some 1
  | 28, .w32 => some 1024
  | _, _ => none

def outBase : Nat := 65536

/-- This kernel, for the shared proof. -/
def K : Red128.Kernel :=
  { body, ps, pval, bcast := 7, outs := [(outBase, .w32)] }

abbrev E := K.E

structure FixedLaunch (L : Launch 𝕜) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨1, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  param : ∀ off w z, pval off w = some z → MemRead.load L.param off w = some (.int z)

theorem FixedLaunch.toK {L : Launch 𝕜} (hF : FixedLaunch L) : K.FixedLaunch L :=
  ⟨hF.ntid, hF.nctaid, hF.cluster, hF.param⟩

theorem nctaid_size {L : Launch 𝕜} (hF : FixedLaunch L) : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl

def c0 {L : Launch 𝕜} (hF : FixedLaunch L) : Fin L.nctaid.size := ⟨0, by rw [nctaid_size hF]; decide⟩

end Sol.NInf
