import Sol.Tc.KStepW0S0
open PtxSem.Semantics

/-! Calibration (fails by design): segment 0 of the k-step proof for warp 0, stage 0, run unchanged
on a mutant of the kernel with the A swizzle mask 112 changed to 96 (PTX line 549): the ldmatrix rows no longer match the tile layout. The proof script is the real one; Lean must reject it. -/
namespace Sol.Tc.Gemm.CalibSwzMask

open Sol.Tc Sol.Tc.Gemm

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The mutant segment. -/
def seg0 : List Instr := [
  .ibin .add ⟨.s, .w32⟩ ⟨299⟩ (.reg ⟨667⟩) (.imm 64),
  .shr ⟨.u, .w32⟩ ⟨300⟩ (.reg ⟨299⟩) (.imm 3),
  .ibin .and ⟨.b, .w32⟩ ⟨301⟩ (.reg ⟨300⟩) (.imm 96),
  .ibin .xor ⟨.b, .w32⟩ ⟨302⟩ (.reg ⟨301⟩) (.reg ⟨299⟩),
  .ldmatrix false [⟨303⟩, ⟨304⟩, ⟨305⟩, ⟨306⟩] (.reg ⟨302⟩ 0),
  .ldmatrix false [⟨307⟩, ⟨308⟩, ⟨309⟩, ⟨310⟩] (.reg ⟨302⟩ 4096),
  .ibin .add ⟨.s, .w32⟩ ⟨311⟩ (.reg ⟨666⟩) (.imm 64),
  .shr ⟨.u, .w32⟩ ⟨312⟩ (.reg ⟨311⟩) (.imm 3),
  .ibin .and ⟨.b, .w32⟩ ⟨313⟩ (.reg ⟨312⟩) (.imm 112),
  .ibin .xor ⟨.b, .w32⟩ ⟨314⟩ (.reg ⟨313⟩) (.reg ⟨311⟩),
  .ldmatrix false [⟨315⟩, ⟨316⟩, ⟨317⟩, ⟨318⟩] (.reg ⟨314⟩ 0),
  .ldmatrix false [⟨319⟩, ⟨320⟩, ⟨321⟩, ⟨322⟩] (.reg ⟨314⟩ 4096)]

set_option maxHeartbeats 40000000 in
theorem seg0_w0_s0 (L : Launch 𝕜) (hL : L.clustered = false) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (A Bt C : Nat → Nat → 𝕜)
    (h234 : ∀ l : Fin 32, FP.ofVal .fp32 ((ths l).regs.get (⟨234⟩ : Reg B32)) = some ((0 : 𝕜) : ExtReal 𝕜))
    (hin : ∀ l : Fin 32,
      (ths l).regs.get (⟨666⟩ : Reg B32) = .int (bAddr 0 0 l.val) ∧
      (ths l).regs.get (⟨667⟩ : Reg B32) = .int (aAddr 0 0 l.val) ∧
      (ths l).regs.get (⟨76⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨77⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨78⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨79⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨80⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨81⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨82⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨83⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 4096)) l.val 0 ∧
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
      (ths l).regs.get (⟨298⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 1 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜))
    (HA : ∀ p, 8192 * 0 ≤ p → p < 8192 * 0 + 8192 → p % 2 = 0 → sh.shared.load p .w16 =
      some (.num .bf16 (A (swz (p - 8192 * 0) / 128) (swz (p - 8192 * 0) % 128 / 2) : ExtReal 𝕜)))
    (HBt : ∀ p, 24576 + 8192 * 0 ≤ p → p < 24576 + 8192 * 0 + 8192 → p % 2 = 0 → sh.shared.load p .w16 =
      some (.num .bf16 (Bt (swz (p - (24576 + 8192 * 0)) / 128) (swz (p - (24576 + 8192 * 0)) % 128 / 2) : ExtReal 𝕜)))
    (HM : ∀ p, sh.mbar p = none)
    : ∃ r, blockRun L (32 * 0) sh (seg0) ths = .ok r ∧
      (∀ l : Fin 32, FP.ofVal .fp32 ((r l).regs.get (⟨234⟩ : Reg B32)) = some ((0 : 𝕜) : ExtReal 𝕜)) ∧
      ∀ l : Fin 32,
      (r l).regs.get (⟨76⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 3 ∧
      (r l).regs.get (⟨77⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 2 ∧
      (r l).regs.get (⟨78⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 1 ∧
      (r l).regs.get (⟨79⟩ : Reg B32) = ldx4Val (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 32) + 0)) l.val 0 ∧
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
      (r l).regs.get (⟨239⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨240⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨241⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨242⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨247⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨248⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨249⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨250⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨255⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨256⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨257⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨258⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨263⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 0).1) (colOf 0 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨264⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 1).1) (colOf 0 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨265⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 2).1) (colOf 0 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨266⟩ : Reg B32) = .num .fp32 ((C (rowOf 0 0 (MmaShape.cAt l.val 3).1) (colOf 0 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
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
      (r l).regs.get (⟨666⟩ : Reg B32) = .int (bAddr 0 0 l.val) ∧
      (r l).regs.get (⟨667⟩ : Reg B32) = .int (aAddr 0 0 l.val) := by
  have hb : 32 * 0 % 32 = 0 := by decide
  refine ⟨?w, ?h, ?o⟩
  case h =>
    unfold blockRun
    simp only [seg0, List.foldlM_cons]
    -- 0: ibin IBin.add { basic := Basic.s, width := Width.w32 } r299 r667 #64
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 1: shr { basic := Basic.u, width := Width.w32 } r300 r299 #3
    rw [lockStep_shrT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 2: ibin IBin.and { basic := Basic.b, width := Width.w32 } r301 r300 #112
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 3: ibin IBin.xor { basic := Basic.b, width := Width.w32 } r302 r301 r299
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 4: ldmatrix tr=false r303,r304,r305,r306 [r302+0]
    rw [lockStep_ldmatrixP L hL _ hb sh _ _ rfl _ (fun j => swz (aAddr 0 0 j + 64) + 0) (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 0))]
    rotate_left
    · intro l; simp [Thread.int?, Thread.eval, hin, h234]; revert l; decide
    · decide
    · intro j _; simp [CTAShared.mbarIn, HM]
    · intro j hj c hc; rw [HA _ (by revert j c; decide) (by revert j c; decide) (by revert j c; decide)]; rfl
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 5: ldmatrix tr=false r307,r308,r309,r310 [r302+4096]
    rw [lockStep_ldmatrixP L hL _ hb sh _ _ rfl _ (fun j => swz (aAddr 0 0 j + 64) + 4096) (tileV A (8192 * 0) (fun j => swz (aAddr 0 0 j + 64) + 4096))]
    rotate_left
    · intro l; simp [Thread.int?, Thread.eval, hin, h234]; revert l; decide
    · decide
    · intro j _; simp [CTAShared.mbarIn, HM]
    · intro j hj c hc; rw [HA _ (by revert j c; decide) (by revert j c; decide) (by revert j c; decide)]; rfl
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 6: ibin IBin.add { basic := Basic.s, width := Width.w32 } r311 r666 #64
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 7: shr { basic := Basic.u, width := Width.w32 } r312 r311 #3
    rw [lockStep_shrT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 8: ibin IBin.and { basic := Basic.b, width := Width.w32 } r313 r312 #112
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 9: ibin IBin.xor { basic := Basic.b, width := Width.w32 } r314 r313 r311
    rw [lockStep_ibinT]
    rotate_left
    · intro l; simp [hin, h234]
    · intro l; simp [hin, h234]
    · intro l; simp [IBin.eval]
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 10: ldmatrix tr=false r315,r316,r317,r318 [r314+0]
    rw [lockStep_ldmatrixP L hL _ hb sh _ _ rfl _ (fun j => swz (bAddr 0 0 j + 64) + 0) (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 0))]
    rotate_left
    · intro l; simp [Thread.int?, Thread.eval, hin, h234]; revert l; decide
    · decide
    · intro j _; simp [CTAShared.mbarIn, HM]
    · intro j hj c hc; rw [HBt _ (by revert j c; decide) (by revert j c; decide) (by revert j c; decide)]; rfl
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    -- 11: ldmatrix tr=false r319,r320,r321,r322 [r314+4096]
    rw [lockStep_ldmatrixP L hL _ hb sh _ _ rfl _ (fun j => swz (bAddr 0 0 j + 64) + 4096) (tileV Bt (24576 + 8192 * 0) (fun j => swz (bAddr 0 0 j + 64) + 4096))]
    rotate_left
    · intro l; simp [Thread.int?, Thread.eval, hin, h234]; revert l; decide
    · decide
    · intro j _; simp [CTAShared.mbarIn, HM]
    · intro j hj c hc; rw [HBt _ (by revert j c; decide) (by revert j c; decide) (by revert j c; decide)]; rfl
    rw [bind_ok]
    simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    rfl
  case o =>
    refine ⟨fun l => ?_, fun l => ?_⟩
    · simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234]
    · simp only [eval_reg, eval_imm32, regs_next, regs_set32, setInt32, get_set32, setAll_regs, foldl_set_regs, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_cons, List.map_nil, List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, Nat.reduceEqDiff, ↓reduceIte, ival_int, fval_num, IBin.eval, Option.getD_some, hin, h234, and_self, and_true, true_and]

end Sol.Tc.Gemm.CalibSwzMask
