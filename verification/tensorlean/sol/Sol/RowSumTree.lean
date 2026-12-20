import Sol.RowSumFinal
import Sol.AddConc

/-!
# The row sum's output as a butterfly tree of per-lane partial sums

`rowsum_f32_tree`: in any finished run on the fixed launch, output cell `65536 + 4 r` holds the
value `tv 5 (32 r)`, where `tv 0 j` is lane `j`'s partial sum `specP j` (written out below from
the row's elements: four accumulators over columns `4 l + k` and `128 + 4 l + k`, combined
`(acc3 + acc1) + (acc2 + acc0)`; `specP_ok` checks the kernel's per-lane term against it for all
256 threads) and `tv (s+1) j` is the `add.f32` instruction
of the partner lane `j xor 2^s`'s stage-`s` value and lane `j`'s own, in that order. This is the
five-step warp butterfly reduction, stated without warp-value variables.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv

namespace Sol.RowSum

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- PTX `add.f32` with default rounding (TensorLean values it as exact addition). -/
def faddF : Fn2 := .fbin .add { rnd := none, ftz := false, sat := false, approx := false, full := false } .f32

/-- Lane `j`'s partial sum, as the kernel's term (the first shuffle's source). -/
def P : SymTerm := match stages with | (_, _, T) :: _ => T | [] => .const 0

def site (s : Nat) : Nat := 337 + 2 * s

/-- The source of shuffle `s` (and, for `s = 5`, the stored value). -/
def Tk : Nat → SymTerm
  | 0 => P
  | s + 1 => .app2 faddF (.var (.warpValue (site s) 0 0)) (Tk s)

def stageHas (s : Nat) : Bool :=
  stages.any fun a => a.1 == site s && a.2.1 == 2 ^ s && Sol.AddConc.teq a.2.2 (Tk s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shape_ok : (List.range 5).all stageHas = true ∧ Sol.AddConc.teq wOut.val (Tk 5) = true ∧
    envFreeT P = true ∧ P.mentions (isWarpOf (stages.map (·.1))) = false := by decide +kernel

attribute [local irreducible] stages P

theorem stage_mem {s : Nat} (hs : s < 5) : (site s, 2 ^ s, Tk s) ∈ stages := by
  have h := List.all_eq_true.mp shape_ok.1 s (List.mem_range.mpr hs)
  simp only [stageHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨x, y, T⟩, hmem, ⟨h1, h2⟩, h3⟩ := h
  simp only at h1 h2 h3
  rw [h1, h2, Sol.AddConc.eq_of_teq h3] at hmem
  exact hmem

/-! ## Each lane's partial sum, written out -/

/-- Replace every integer subterm that evaluates under `ce` by its value (through `app1`/`app2`). -/
def foldC (ce : Var → Option ℤ) : SymTerm → SymTerm
  | .app1 f a => match (SymTerm.app1 f a).eval ce with
    | some z => .const z
    | none => .app1 f (foldC ce a)
  | .app2 f a b => match (SymTerm.app2 f a b).eval ce with
    | some z => .const z
    | none => .app2 f (foldC ce a) (foldC ce b)
  | t => match t.eval ce with
    | some z => .const z
    | none => t

theorem foldC_eval {ce : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hce : ConcSound ce envV M₀) : ∀ t : SymTerm, (foldC ce t).evalVal envV M₀ = t.evalVal envV M₀
  | .app1 f a => by
    unfold foldC; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · simp only [SymTerm.evalVal, foldC_eval hce a]
  | .app2 f a b => by
    unfold foldC; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · simp only [SymTerm.evalVal, foldC_eval hce a, foldC_eval hce b]
  | .const _ | .var _ | .app3 .. | .unknown => by
    unfold foldC; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · rfl

/-- Element `c` of row `r` of `x` (row-major fp32 at byte 4096, rows of 256): half `c % 2` of the
64-bit cell at `4096 + 1024 r + 8 (c / 2)`. -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64) (.app1 (.initCell .w64) (.const ((4096 + 1024 * r + 8 * (c / 2) : Nat) : ℤ)))

def fadd (a b : SymTerm) : SymTerm := .app2 faddF a b

/-- Lane `l` of warp `r` sums columns `4 l + k` and `128 + 4 l + k` into accumulator `k`
(starting from +0.0), then combines `(acc3 + acc1) + (acc2 + acc0)`. -/
def specP (j : Nat) : SymTerm :=
  let r := j / 32
  let l := j % 32
  let acc (k : Nat) := fadd (fadd (.const 0) (xel r (4 * l + k))) (xel r (128 + 4 * l + k))
  fadd (fadd (acc 3) (acc 1)) (fadd (acc 2) (acc 0))

set_option maxHeartbeats 0 in
theorem specP_ok : (List.range 256).all (fun j => Sol.AddConc.teq (foldC (ceT j) P) (specP j)) = true := by
  decide +kernel

theorem P_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    P.evalVal (gridEnvV L E.ntid c j) M₀ = (specP j.val).evalVal (gridEnvV L E.ntid c j) M₀ := by
  have hce : ConcSound (ceT j.val) (gridEnvV L E.ntid c j) M₀ :=
    ⟨ceT_grid hF M₀ c j, fun a w z h => by simp [ceT, ceL] at h⟩
  have h := List.all_eq_true.mp specP_ok j.val (List.mem_range.mpr j.isLt)
  rw [← foldC_eval hce P, Sol.AddConc.eq_of_teq h]

/-- The tree: stage 0 is each lane's partial sum `specP`, stage `s+1` adds the partner's stage-`s` value
(lane `j xor 2^s` of the same warp) to lane `j`'s. -/
noncomputable def tv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => (specP j.val).evalVal (gridEnvV L E.ntid c j) M₀
  | s + 1, j => do faddF.evalVal (gridEnvV L E.ntid c j) M₀ (← tv L M₀ c s (partner (2 ^ s) j)) (← tv L M₀ c s j)

theorem Tk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ j, (Tk s).evalVal (envR L M₀ c j) M₀ = tv L M₀ c s j
  | 0, _, j => by
    show P.evalVal (envR L M₀ c j) M₀ = (specP j.val).evalVal (gridEnvV L E.ntid c j) M₀
    rw [← P_eval hF M₀ c j]
    exact evalVal_congr_P (e₁ := envR L M₀ c j) (e₂ := gridEnvV L E.ntid c j) M₀
      (P := isWarpOf (stages.map (·.1))) (fun v hv => stageEnvs_other M₀ _ _ j v hv) P
      shape_ok.2.2.1 shape_ok.2.2.2
  | s + 1, hs, j => by
    have ih := Tk_eval hF M₀ c s (by omega)
    have hm := stage_mem (s := s) (by omega)
    have hpart := stage_part M₀ stages_ok.1 hm (gridEnvV L E.ntid c) j
    have hsrc := stage_src M₀ stages_ok.1 hm (gridEnvV L E.ntid c) (partner (2 ^ s) j)
    simp only [Tk, SymTerm.evalVal, tv]
    unfold envR at ih ⊢
    rw [hpart, ← hsrc, ih, ih]
    cases tv L M₀ c s (partner (2 ^ s) j) <;> cases tv L M₀ c s j <;> try rfl
    exact fn2_evalVal_congr M₀ rfl _ _

theorem rowsum_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 8), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, tv L M₀ (c0 hF) 5 ⟨32 * r, by show _ < 256; omega⟩ = some u → Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 32 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := rowsum_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq shape_ok.2.1, Tk_eval hF M₀ (c0 hF) 5 le_rfl]
  exact hu

end Sol.RowSum

#print axioms Sol.RowSum.rowsum_f32_tree
