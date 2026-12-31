import Sol.Tc.KStepW0S0
open PtxSem.Semantics

/-! Calibration (fails by design): segment 1 of the k-step proof for warp 0, stage 0, run unchanged
on a mutant of the kernel with the first mma's B registers swapped ({%r87, %r86} to {%r86, %r87}, PTX line 562): its B fragment is the wrong k half. The proof script is the real one; Lean must reject it. -/
namespace Sol.Tc.Gemm.CalibBFrag

open Sol.Tc Sol.Tc.Gemm

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The mutant segment. -/
def seg1 : List Instr := [
  .mmaSync .m16n8k16 .bf16 [⟨323⟩, ⟨324⟩, ⟨325⟩, ⟨326⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨86⟩, ⟨87⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false,
  .fbin .add {} .f32 ⟨327⟩ (.reg ⟨239⟩) (.reg ⟨323⟩),
  .fbin .add {} .f32 ⟨328⟩ (.reg ⟨324⟩) (.reg ⟨240⟩),
  .fbin .add {} .f32 ⟨329⟩ (.reg ⟨325⟩) (.reg ⟨241⟩),
  .fbin .add {} .f32 ⟨330⟩ (.reg ⟨326⟩) (.reg ⟨242⟩),
  .mmaSync .m16n8k16 .bf16 [⟨331⟩, ⟨332⟩, ⟨333⟩, ⟨334⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨85⟩, ⟨84⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false,
  .fbin .add {} .f32 ⟨335⟩ (.reg ⟨247⟩) (.reg ⟨331⟩),
  .fbin .add {} .f32 ⟨336⟩ (.reg ⟨332⟩) (.reg ⟨248⟩),
  .fbin .add {} .f32 ⟨337⟩ (.reg ⟨333⟩) (.reg ⟨249⟩),
  .fbin .add {} .f32 ⟨338⟩ (.reg ⟨334⟩) (.reg ⟨250⟩),
  .mmaSync .m16n8k16 .bf16 [⟨339⟩, ⟨340⟩, ⟨341⟩, ⟨342⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨91⟩, ⟨90⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false,
  .fbin .add {} .f32 ⟨343⟩ (.reg ⟨255⟩) (.reg ⟨339⟩),
  .fbin .add {} .f32 ⟨344⟩ (.reg ⟨340⟩) (.reg ⟨256⟩),
  .fbin .add {} .f32 ⟨345⟩ (.reg ⟨341⟩) (.reg ⟨257⟩),
  .fbin .add {} .f32 ⟨346⟩ (.reg ⟨342⟩) (.reg ⟨258⟩),
  .mmaSync .m16n8k16 .bf16 [⟨347⟩, ⟨348⟩, ⟨349⟩, ⟨350⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨89⟩, ⟨88⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false,
  .fbin .add {} .f32 ⟨351⟩ (.reg ⟨263⟩) (.reg ⟨347⟩),
  .fbin .add {} .f32 ⟨352⟩ (.reg ⟨348⟩) (.reg ⟨264⟩),
  .fbin .add {} .f32 ⟨353⟩ (.reg ⟨349⟩) (.reg ⟨265⟩),
  .fbin .add {} .f32 ⟨354⟩ (.reg ⟨350⟩) (.reg ⟨266⟩)]

set_option maxHeartbeats 40000000 in
theorem seg1_w0_s0 (L : Launch 𝕜) (hL : L.clustered = false) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (A Bt C : Nat → Nat → 𝕜)
    (h234 : ∀ l : Fin 32, FP.ofVal .fp32 ((ths l).regs.get (⟨234⟩ : Reg B32)) = some ((0 : 𝕜) : ExtReal 𝕜))
    (hin : ∀ l : Fin 32,
      (ths l).regs.get (⟨76⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨77⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨78⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨79⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨84⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨85⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨86⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨87⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨88⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨89⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨90⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨91⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨239⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨240⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨241⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨242⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨247⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨248⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨249⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨250⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨255⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨256⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨257⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨258⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨263⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨264⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨265⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨266⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨80⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨81⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨82⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨83⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨271⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨272⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨273⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨274⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨279⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨280⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨281⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨282⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨287⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨288⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨289⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨290⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨295⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨296⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨297⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨298⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨303⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨304⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨305⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨306⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨307⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨308⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨309⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨310⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨315⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨316⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨317⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨318⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨319⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨320⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨321⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨322⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨666⟩ : Reg B32) = .int (bAddr 0 0 l.val) ∧
      (ths l).regs.get (⟨667⟩ : Reg B32) = .int (aAddr 0 0 l.val))
    : ∃ r, blockRun L (32 * 0) sh (seg1) ths = .ok r ∧
      (∀ l : Fin 32, FP.ofVal .fp32 ((r l).regs.get (⟨234⟩ : Reg B32)) = some ((0 : 𝕜) : ExtReal 𝕜)) ∧
      ∀ l : Fin 32,
      (r l).regs.get (⟨80⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 3 ∧
      (r l).regs.get (⟨81⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨82⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨83⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨84⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 3 ∧
      (r l).regs.get (⟨85⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 2 ∧
      (r l).regs.get (⟨86⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 1 ∧
      (r l).regs.get (⟨87⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 0)) l.val 0 ∧
      (r l).regs.get (⟨88⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 3 ∧
      (r l).regs.get (⟨89⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨90⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨91⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 32) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨271⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨272⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨273⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨274⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨279⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨280⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨281⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨282⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨287⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨288⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨289⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨290⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨295⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 0).1) (colOf 0 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨296⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 1).1) (colOf 0 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨297⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 2).1) (colOf 0 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨298⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨303⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 0 ∧
      (r l).regs.get (⟨304⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 1 ∧
      (r l).regs.get (⟨305⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 2 ∧
      (r l).regs.get (⟨306⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0)) l.val 3 ∧
      (r l).regs.get (⟨307⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨308⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨309⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨310⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096)) l.val 3 ∧
      (r l).regs.get (⟨315⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 0 ∧
      (r l).regs.get (⟨316⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 1 ∧
      (r l).regs.get (⟨317⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 2 ∧
      (r l).regs.get (⟨318⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0)) l.val 3 ∧
      (r l).regs.get (⟨319⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨320⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨321⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨322⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096)) l.val 3 ∧
      (r l).regs.get (⟨327⟩ : Reg B32) = .num .fp32 (((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 0 (MmaShape.cAt l.val 0).2) + mmaAcc (fragA A 0 0 1) (fragB Bt 0 0 1) (fun _ _ => 0) l.val 0) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨328⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 0 1) (fun _ _ => 0) l.val 1 + C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 0 (MmaShape.cAt l.val 1).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨329⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 0 1) (fun _ _ => 0) l.val 2 + C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 0 (MmaShape.cAt l.val 2).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨330⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 0 1) (fun _ _ => 0) l.val 3 + C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 0 (MmaShape.cAt l.val 3).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨335⟩ : Reg B32) = .num .fp32 (((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 1 (MmaShape.cAt l.val 0).2) + mmaAcc (fragA A 0 0 1) (fragB Bt 0 1 1) (fun _ _ => 0) l.val 0) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨336⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 1 1) (fun _ _ => 0) l.val 1 + C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 1 (MmaShape.cAt l.val 1).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨337⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 1 1) (fun _ _ => 0) l.val 2 + C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 1 (MmaShape.cAt l.val 2).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨338⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 1 1) (fun _ _ => 0) l.val 3 + C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 1 (MmaShape.cAt l.val 3).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨343⟩ : Reg B32) = .num .fp32 (((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 2 (MmaShape.cAt l.val 0).2) + mmaAcc (fragA A 0 0 1) (fragB Bt 0 2 1) (fun _ _ => 0) l.val 0) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨344⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 2 1) (fun _ _ => 0) l.val 1 + C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 2 (MmaShape.cAt l.val 1).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨345⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 2 1) (fun _ _ => 0) l.val 2 + C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 2 (MmaShape.cAt l.val 2).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨346⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 2 1) (fun _ _ => 0) l.val 3 + C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 2 (MmaShape.cAt l.val 3).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨351⟩ : Reg B32) = .num .fp32 (((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 3 (MmaShape.cAt l.val 0).2) + mmaAcc (fragA A 0 0 1) (fragB Bt 0 3 1) (fun _ _ => 0) l.val 0) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨352⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 3 1) (fun _ _ => 0) l.val 1 + C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 3 (MmaShape.cAt l.val 1).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨353⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 3 1) (fun _ _ => 0) l.val 2 + C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 3 (MmaShape.cAt l.val 2).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨354⟩ : Reg B32) = .num .fp32 (((mmaAcc (fragA A 0 0 1) (fragB Bt 0 3 1) (fun _ _ => 0) l.val 3 + C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2)) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨666⟩ : Reg B32) = .int (bAddr 0 0 l.val) ∧
      (r l).regs.get (⟨667⟩ : Reg B32) = .int (aAddr 0 0 l.val) := by
  have hb : 32 * 0 % 32 = 0 := by decide
  refine ⟨?w, ?h, ?o⟩
  case h =>
    unfold blockRun
    simp only [seg1, List.foldlM_cons]
    -- 12: mma d=r323,r324,r325,r326 a=r79,r78,r77,r76 b=r87,r86 c=r234,r234,r234,r234 f16=false
    rw [lockStep_mmaX L _ hb sh _ _ _ _ _ rfl (fragA A 0 0 1) (fragB Bt 0 0 1) (fun _ _ => 0)]
    rotate_left
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 13: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r327 r239 r323
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 14: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r328 r324 r240
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 15: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r329 r325 r241
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 16: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r330 r326 r242
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 17: mma d=r331,r332,r333,r334 a=r79,r78,r77,r76 b=r85,r84 c=r234,r234,r234,r234 f16=false
    rw [lockStep_mmaX L _ hb sh _ _ _ _ _ rfl (fragA A 0 0 1) (fragB Bt 0 1 1) (fun _ _ => 0)]
    rotate_left
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 18: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r335 r247 r331
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 19: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r336 r332 r248
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 20: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r337 r333 r249
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 21: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r338 r334 r250
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 22: mma d=r339,r340,r341,r342 a=r79,r78,r77,r76 b=r91,r90 c=r234,r234,r234,r234 f16=false
    rw [lockStep_mmaX L _ hb sh _ _ _ _ _ rfl (fragA A 0 0 1) (fragB Bt 0 2 1) (fun _ _ => 0)]
    rotate_left
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 23: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r343 r255 r339
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 24: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r344 r340 r256
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 25: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r345 r341 r257
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 26: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r346 r342 r258
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 27: mma d=r347,r348,r349,r350 a=r79,r78,r77,r76 b=r89,r88 c=r234,r234,r234,r234 f16=false
    rw [lockStep_mmaX L _ hb sh _ _ _ _ _ rfl (fragA A 0 0 1) (fragB Bt 0 3 1) (fun _ _ => 0)]
    rotate_left
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [Tc.elemOfCell, Val.half, FP.ofVal, ldx4Val, tileV, fragA, fragB, hin, h234] <;> (congr 1 <;> (revert l; decide))
    · intro l i hi; interval_cases i <;> simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 28: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r351 r263 r347
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 29: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r352 r348 r264
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 30: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r353 r349 r265
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 31: fbin FBin.add { rnd := none, ftz := false, sat := false, approx := false, full := false } FTy.f32 r354 r350 r266
    rw [lockStep_faddT _ _ _ _ _ rfl]
    rotate_left
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · intro l; simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rfl
  case o =>
    refine ⟨fun l => ?_, fun l => ?_⟩
    · simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234, and_self, and_true, true_and]

end Sol.Tc.Gemm.CalibBFrag
