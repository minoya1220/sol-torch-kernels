import Sol.Tc.KRun
open PtxSem.Semantics

/-! # The GEMM's k-step block, for every warp and stage

The table before the block, the entries the theorem is about after it, one run of the block over the
table by the kernel (`block_run`), and `run_sound`. -/
namespace Sol.Tc.Gemm

/-- What the block's inputs hold: the zero, A's and B's fragments of k-step 1, the accumulators
and the row addresses. -/
def before : Tab :=
  (234, .zero) :: ((List.range 2).flatMap fun i => (List.range 4).map fun m => (76 + 4 * i + m, .frag false 1 i (3 - m))) ++
  ((List.range 2).flatMap fun i => (List.range 4).map fun m => (84 + 4 * i + m, .frag true 1 i (3 - m))) ++
  ((List.range 2).flatMap fun i => (List.range 4).flatMap fun j => (List.range 4).map fun e =>
    (239 + 32 * i + 8 * j + e, .acc i j e [])) ++
  [(666, .int (.adr true)), (667, .int (.adr false))]

/-- What its outputs hold: the accumulators plus the products of k-steps 1 and 2, and the fragments of
k-step 3. -/
def after : Tab :=
  ((List.range 2).flatMap fun i => (List.range 4).flatMap fun j => (List.range 4).map fun e =>
    (415 + 32 * i + 8 * j + e, .acc i j e [1, 2])) ++
  ((List.range 2).flatMap fun i => (List.range 4).map fun m => (391 + 4 * i + m, .frag false 3 i m)) ++
  ((List.range 2).flatMap fun i => (List.range 4).map fun m => (403 + 4 * i + m, .frag true 3 i m))

theorem block_run : runsTo before blockList after = true := by decide +kernel

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The GEMM kernel's k-step block (PTX lines 547 to 714), for any warp `w` of the CTA and any stage `s`
of the 3-stage pipeline: from the fragments of k-step 1 and the accumulators,
the block leaves each accumulator plus the products of k-steps 1 and 2 in its output register, and
the fragments of k-step 3 in theirs. -/
theorem kstep (w s : Nat) (hw : w < 4) (hs : s < 3) (L : Launch 𝕜) (hL : L.clustered = false) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (A Bt C : Nat → Nat → 𝕜)
    (h234 : ∀ l : Fin 32, FP.ofVal .fp32 ((ths l).regs.get (⟨234⟩ : Reg B32)) = some ((0 : 𝕜) : ExtReal 𝕜))
    (hin : ∀ l : Fin 32,
      (ths l).regs.get (⟨76⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨77⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨78⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨79⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨80⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨81⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨82⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨83⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 32) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨84⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 0)) l.val 3 ∧
      (ths l).regs.get (⟨85⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 0)) l.val 2 ∧
      (ths l).regs.get (⟨86⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 0)) l.val 1 ∧
      (ths l).regs.get (⟨87⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 0)) l.val 0 ∧
      (ths l).regs.get (⟨88⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 4096)) l.val 3 ∧
      (ths l).regs.get (⟨89⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 4096)) l.val 2 ∧
      (ths l).regs.get (⟨90⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 4096)) l.val 1 ∧
      (ths l).regs.get (⟨91⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 32) + 4096)) l.val 0 ∧
      (ths l).regs.get (⟨239⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨240⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨241⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨242⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨247⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨248⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨249⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨250⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨255⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨256⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨257⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨258⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨263⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨264⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨265⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨266⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨271⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨272⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨273⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨274⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨279⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨280⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨281⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨282⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨287⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨288⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨289⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨290⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨295⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨296⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨297⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨298⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (ths l).regs.get (⟨666⟩ : Reg B32) = .int (bAddr w s l.val) ∧
      (ths l).regs.get (⟨667⟩ : Reg B32) = .int (aAddr w s l.val))
    (HA : ∀ m, m < 64 → ∀ k, k < 64 → sh.shared.load (8192 * s + swz (128 * m + 2 * k)) .w16 =
      some (.num .bf16 (A m k : ExtReal 𝕜)))
    (HBt : ∀ n, n < 64 → ∀ k, k < 64 → sh.shared.load (24576 + 8192 * s + swz (128 * n + 2 * k)) .w16 =
      some (.num .bf16 (Bt n k : ExtReal 𝕜)))
    (HM : ∀ p, sh.mbar p = none) :
    ∃ r, blockRun L (32 * w) sh blockList ths = .ok r ∧ ∀ l : Fin 32,
      (r l).regs.get (⟨415⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨416⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨417⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨418⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨423⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨424⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨425⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨426⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨431⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨432⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨433⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨434⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨439⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨440⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨441⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨442⟩ : Reg B32) = .num .fp32 ((C (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 0 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨447⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 0 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨448⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 0 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨449⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 0 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨450⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 0 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨455⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 1 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨456⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 1 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨457⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 1 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨458⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 1 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨463⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 2 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨464⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 2 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨465⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 2 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨466⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 2 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨471⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 0).1) (colOf w 3 (MmaShape.cAt l.val 0).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨472⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 1).1) (colOf w 3 (MmaShape.cAt l.val 1).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨473⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 2).1) (colOf w 3 (MmaShape.cAt l.val 2).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨474⟩ : Reg B32) = .num .fp32 ((C (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 1 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) + kstepSum A Bt 2 (rowOf w 1 (MmaShape.cAt l.val 3).1) (colOf w 3 (MmaShape.cAt l.val 3).2) : 𝕜) : ExtReal 𝕜) ∧
      (r l).regs.get (⟨391⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 0)) l.val 0 ∧
      (r l).regs.get (⟨392⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 0)) l.val 1 ∧
      (r l).regs.get (⟨393⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 0)) l.val 2 ∧
      (r l).regs.get (⟨394⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 0)) l.val 3 ∧
      (r l).regs.get (⟨395⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨396⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨397⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨398⟩ : Reg B32) = ldx4Val (tileV A (8192 * s) (fun j => swz (aAddr w s j + 96) + 4096)) l.val 3 ∧
      (r l).regs.get (⟨403⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 0)) l.val 0 ∧
      (r l).regs.get (⟨404⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 0)) l.val 1 ∧
      (r l).regs.get (⟨405⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 0)) l.val 2 ∧
      (r l).regs.get (⟨406⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 0)) l.val 3 ∧
      (r l).regs.get (⟨407⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 4096)) l.val 0 ∧
      (r l).regs.get (⟨408⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 4096)) l.val 1 ∧
      (r l).regs.get (⟨409⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 4096)) l.val 2 ∧
      (r l).regs.get (⟨410⟩ : Reg B32) = ldx4Val (tileV Bt (24576 + 8192 * s) (fun j => swz (bAddr w s j + 96) + 4096)) l.val 3 := by
  have h0 : Holds A Bt C w s before ths := Holds.of_forall fun l => ⟨h234 l, hin l⟩
  obtain ⟨r, hr, h1⟩ := runsTo_sound hL hw hs (tile_at sh A (8192 * s) (by omega) HA)
    (tile_at sh Bt (24576 + 8192 * s) (by omega) HBt) HM block_run h0
  exact ⟨r, hr, h1⟩

end Sol.Tc.Gemm
