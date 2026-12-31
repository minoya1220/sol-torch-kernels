import Sol.MeanFinal
import Sol.Red128Tree

/-!
# The 128-lane row mean's output: the reciprocal of the count times the sum of four warp sums

`mean128_f32_tree`: in any finished run on the fixed launch, output cell `65536 + 4 r` holds
`rcp (1024.0) * ((W (4 r) + W (4 r + 1)) + (W (4 r + 2) + W (4 r + 3)))`, each `+` the kernel's
`add.f32`, `rcp` its `rcp.rn.f32` of the count parameter and `*` its `mul.f32`, where
`W m = tv 5 (32 m)` is warp `m`'s five-step butterfly sum of the per-lane partial sums `specP2`
(written out below from the row's elements: four accumulators over columns `4 l + k` and
`512 + 4 l + k`, combined `(acc3 + acc1) + (acc2 + acc0)`; `specP2_ok` checks the kernel's per-lane
term against it for all 256 threads). The four warp sums reach lane `128 r` through shared memory:
lane 0 of each warp stores its warp's sum, and after the barrier lane `j` loads warp
`4 (j / 128) + j % 4`'s. This is stated without warp-value variables.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (faddF foldC3 foldC3_eval fadd)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.Mean
open Sol.Red128.Kernel (bflySrc ldSrc xel envR2 chain_eval lane_eval pulls_eval team_src)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Lane `j`'s partial sum, as the kernel's term (the first butterfly's source). -/
def P : SymTerm := K.sent 339

def site (s : Nat) : Nat := 339 + 2 * s

/-- The source of butterfly `s` of the warp reduction (and, for `s = 5`, the stored value). -/
def Tk : Nat → SymTerm
  | 0 => P
  | s + 1 => .app2 faddF (.var (.warpValue (site s) 0 0)) (Tk s)

/-- After the load: the loaded value, then the two butterflies, each adding the partner's second. -/
def Uk : Nat → SymTerm
  | 0 => .var (.warpValue 362 2 0)
  | s + 1 => .app2 faddF (Uk s) (.var (.warpValue (363 + 2 * s) 0 0))

/-- The kernel's `mul.f32`. -/
def fmulF : Fn2 := .fbin .mul { rnd := none, ftz := false, sat := false, approx := false, full := false } .f32

/-- The kernel's `rcp.rn.f32`. -/
def frcpF : Fn1 := .fun1 .rcp { rnd := none, ftz := false, sat := false, approx := false, full := false } .f32

/-- The launch's count parameter, 1024.0 as fp32 bits. -/
def countBits : ℤ := 1149239296

set_option maxHeartbeats 0 in
theorem shape_ok : K.chain 5 site Tk = true ∧ K.pulls (.warpValue 362 2 0) (Tk 5) ldSrc = true ∧
    K.chain 2 (fun s => 363 + 2 * s) Uk = true ∧ Sol.AddConc.teq (K.out 0).val (.app2 fmulF (.app1 frcpF (.const countBits)) (Uk 2)) = true ∧
    K.closedAt (fun _ => P) 0 = true := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs P

/-- Lane `l` of team `r` sums columns `4 l + k` and `512 + 4 l + k` into accumulator `k` (starting
from +0.0), then combines `(acc3 + acc1) + (acc2 + acc0)`. -/
def specP2 (j : Nat) : SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := fadd (fadd (.const 0) (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  fadd (fadd (acc 3) (acc 1)) (fadd (acc 2) (acc 0))

set_option maxHeartbeats 0 in
theorem spec_free : (List.range 256).all (K.closedAt specP2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP2_ok : (List.range 256).all (fun j => Sol.AddConc.teq (foldC3 (K.ceT j) P) (specP2 j)) = true := by
  decide +kernel

/-- The warp tree: stage 0 is each lane's partial sum `specP2`, stage `s+1` adds the partner's stage-`s`
value (lane `j xor 2^s` of the same warp) to lane `j`'s, partner first. -/
noncomputable def tv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => (specP2 j.val).evalVal (gridEnvV L E.ntid c j) M₀
  | s + 1, j => do faddF.evalVal (gridEnvV L E.ntid c j) M₀ (← tv L M₀ c s (srcFin (bflySrc (2 ^ s)) j)) (← tv L M₀ c s j)

theorem Tk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ j, (Tk s).evalVal (K.envR2 L M₀ c j) M₀ = tv L M₀ c s j :=
  chain_eval ok M₀ c shape_ok.1 (lane_eval ok hF.toK M₀ c specP2_ok spec_free) fun s j h h' => by
    simp only [Tk, tv, SymTerm.evalVal, h, h']
    cases tv L M₀ c s (srcFin (bflySrc (2 ^ s)) j) <;> cases tv L M₀ c s j <;> try rfl
    exact fn2_evalVal_congr M₀ rfl _ _

/-- After the barrier: stage 0 is the warp sum lane `j` loads (warp `4 (j / 128) + j % 4`'s), stage
`s+1` adds the partner's stage-`s` value (lane `j xor 2^s`) to lane `j`'s, own first. -/
noncomputable def uv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => tv L M₀ c 5 (srcFin ldSrc j)
  | s + 1, j => do faddF.evalVal (gridEnvV L E.ntid c j) M₀ (← uv L M₀ c s j) (← uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j))

theorem Uk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 2 → ∀ j, (Uk s).evalVal (K.envR2 L M₀ c j) M₀ = uv L M₀ c s j :=
  chain_eval ok M₀ c shape_ok.2.2.1
    (fun j => (pulls_eval ok M₀ c shape_ok.2.1 j).trans (Tk_eval hF M₀ c 5 le_rfl _)) fun s j h h' => by
    simp only [Uk, uv, SymTerm.evalVal, h, h']
    cases uv L M₀ c s j <;> cases uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j) <;> try rfl
    exact fn2_evalVal_congr M₀ rfl _ _

/-- Warp `m`'s sum: lane `32 m`'s value after the five butterflies. -/
noncomputable def W (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (m : Nat) (hm : m < 8) :
    Option (Val 𝕜) :=
  tv L M₀ c 5 ⟨32 * m, by show _ < 256; omega⟩

/-- Team `r`'s value: `(W (4 r) + W (4 r + 1)) + (W (4 r + 2) + W (4 r + 3))`, each `+` the kernel's
`add.f32`. -/
noncomputable def teamVal (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    Option (Val 𝕜) := do
  let e := gridEnvV L E.ntid c ⟨128 * r, by show _ < 256; omega⟩
  let e2 := gridEnvV L E.ntid c ⟨128 * r + 2, by show _ < 256; omega⟩
  let a ← (do
    let x ← W L M₀ c (4 * r) (by omega)
    let y ← W L M₀ c (4 * r + 1) (by omega)
    faddF.evalVal e M₀ x y)
  let b ← (do
    let x ← W L M₀ c (4 * r + 2) (by omega)
    let y ← W L M₀ c (4 * r + 3) (by omega)
    faddF.evalVal e2 M₀ x y)
  faddF.evalVal e M₀ a b

theorem uv2_team {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    uv L M₀ c 2 ⟨128 * r, by show _ < 256; omega⟩ = teamVal L M₀ c r hr := by
  obtain ⟨b1, b0, b2, l0, l1, l2, l3⟩ := team_src (K := K) r hr
  simp only [uv]
  rw [b1, b0, b2, l0, l1, l2, l3]; rfl

theorem mean128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, (do
        let k ← frcpF.evalVal M₀ (.int countBits)
        let t ← teamVal L M₀ (c0 hF) r hr
        fmulF.evalVal (gridEnvV L E.ntid (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ k t) = some u →
        Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := mean128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2.2.1]
  simp only [SymTerm.evalVal]
  rw [Uk_eval hF M₀ (c0 hF) 2 le_rfl, uv2_team M₀ (c0 hF) r hr]
  rw [← hu]
  show (do
      let k ← frcpF.evalVal M₀ (.int countBits)
      let t ← teamVal L M₀ (c0 hF) r hr
      fmulF.evalVal (K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ k t) = _
  cases frcpF.evalVal M₀ (.int countBits) <;> cases teamVal L M₀ (c0 hF) r hr <;> try rfl
  exact fn2_evalVal_congr (f := fmulF) M₀ (by decide) _ _

end Sol.Mean

#print axioms Sol.Mean.mean128_f32_tree
