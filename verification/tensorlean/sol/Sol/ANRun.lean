import Sol.Red128Sound
import Reconstruct.StmtElab

/-!
# The 128-lane row `any` on one fixed launch: the per-thread runs

`Sol.VMRun` for the `any` kernel (fp32 input, bool output): each lane keeps one fp32 value, 1.0 once
it has seen a nonzero element and 0.0 before, combined by the kernel's max; lane 0 of each team
writes one byte, the low byte of the value converted to an unsigned 16-bit integer, at byte
`65536 + r`.

The launch is one CTA of 256 threads, 2 rows of 1024 fp32 values at byte 4096, row stride 1024, output stride 1. `K` gives this kernel to the shared proof (`Sol.Red128Run`,
`Sol.Red128Sound`), and `FixedLaunch` is the launch assumption.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend

namespace Sol.AN

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def body : Stmt := stmt_of% (include_str "red128_any.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
  (28, .w32, true)]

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
  { body, ps, pval, bcast := 7, outs := [(outBase, .w8)] }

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

end Sol.AN
