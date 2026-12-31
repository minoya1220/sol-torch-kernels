import Sol.Red128Sound
import Reconstruct.StmtElab

/-!
# The 128-lane row standard deviation and mean (`std_mean`) on one fixed launch: the per-thread runs

`Sol.VMRun` for the `std_mean` kernel: each lane keeps a four-value state (Welford's count, mean
and sum of squared deviations, and a plain sum for the mean), so each butterfly shuffles four values
and lane 0 of each warp stores four values in four shared buffers. Lane 0 of each team writes two
outputs: the variance at byte 65536 and the mean at byte 69632, each with stride 1.

The launch is one CTA of 256 threads, 2 rows of 1024 fp32 values at byte 4096, row stride 1024, the row length 1024.0 and the correction 1.0. `K` gives this kernel to the shared proof (`Sol.Red128Run`,
`Sol.Red128Sound`), and `FixedLaunch` is the launch assumption.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend

namespace Sol.SM

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def body : Stmt := stmt_of% (include_str "red128_std_mean.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutla_0"
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
  (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, false), (48, .w32, false)]

def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096
  | 8, .w64 => some 65536
  | 16, .w64 => some 69632
  | 24, .w32 => some 2
  | 28, .w32 => some 1024
  | 32, .w32 => some 1
  | 36, .w32 => some 1
  | 40, .w32 => some 1024
  | 44, .w32 => some 1149239296
  | 48, .w32 => some 1065353216
  | _, _ => none

def outBase : Nat := 65536
/-- The mean's output. -/
def outBase2 : Nat := 69632

/-- This kernel, for the shared proof. -/
def K : Red128.Kernel :=
  { body, ps, pval, bcast := 5, outs := [(outBase, .w32), (outBase2, .w32)] }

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

end Sol.SM
