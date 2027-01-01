import Sol.Tc.KStep
open PtxSem.Semantics

/-! Calibration: this file must fail. The k-step proof's check (`block_run`) on three mutants of the
block, each with one instruction replaced; the replaced instruction is pinned to the kernel's by `rfl`. -/
namespace Sol.Tc.Gemm.Calib

/-- PTX line 549: A's swizzle mask 112 becomes 96, so its `ldmatrix` rows leave the tile layout. -/
example : blockList[2]? = some (.ibin .and ⟨.b, .w32⟩ ⟨301⟩ (.reg ⟨300⟩) (.imm 112)) := rfl
theorem swizzle_mask : runsTo before (blockList.set 2 (.ibin .and ⟨.b, .w32⟩ ⟨301⟩ (.reg ⟨300⟩) (.imm 96)))
    after = true := by decide +kernel

/-- PTX line 562: the first mma's B registers swapped, so its B fragment has the wrong half of k. -/
example : blockList[12]? = some (.mmaSync .m16n8k16 .bf16 [⟨323⟩, ⟨324⟩, ⟨325⟩, ⟨326⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩]
    [⟨87⟩, ⟨86⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false) := rfl
theorem b_fragment : runsTo before (blockList.set 12 (.mmaSync .m16n8k16 .bf16 [⟨323⟩, ⟨324⟩, ⟨325⟩, ⟨326⟩]
    [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨86⟩, ⟨87⟩] [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false)) after = true := by decide +kernel

/-- PTX line 564: the first accumulator add reads `%r240` for `%r239`, C's element of another column. -/
example : blockList[13]? = some (.fbin .add {} .f32 ⟨327⟩ (.reg ⟨239⟩) (.reg ⟨323⟩)) := rfl
theorem acc_register : runsTo before (blockList.set 13 (.fbin .add {} .f32 ⟨327⟩ (.reg ⟨240⟩) (.reg ⟨323⟩)))
    after = true := by decide +kernel

/-- Where the runs of the three mutants stop, in instructions done: at the `ldmatrix` that reads the row
address, at the mma, and at the add. The kernel's block runs through all 104. -/
example : [blockList.set 2 (.ibin .and ⟨.b, .w32⟩ ⟨301⟩ (.reg ⟨300⟩) (.imm 96)),
    blockList.set 12 (.mmaSync .m16n8k16 .bf16 [⟨323⟩, ⟨324⟩, ⟨325⟩, ⟨326⟩] [⟨79⟩, ⟨78⟩, ⟨77⟩, ⟨76⟩] [⟨86⟩, ⟨87⟩]
      [⟨234⟩, ⟨234⟩, ⟨234⟩, ⟨234⟩] false),
    blockList.set 13 (.fbin .add {} .f32 ⟨327⟩ (.reg ⟨240⟩) (.reg ⟨323⟩)), blockList].map
      (fun is => ((List.range 105).filter fun n => (run before (is.take n)).isSome).length - 1) = [4, 12, 13, 104] := by
  decide +kernel

end Sol.Tc.Gemm.Calib
