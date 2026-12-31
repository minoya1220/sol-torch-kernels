import Sol.MeanFinal
import Sol.RowSumTree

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
open Sol.RowSum (faddF foldC foldC_eval fadd)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.Mean
open Sol.Red128.Kernel (bflySrc findOwn findPull findOwn_mem findPull_mem lt256 ceT_sound2 envR2)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Lane `j`'s partial sum, as the kernel's term (the first butterfly's source). -/
def P : SymTerm := match findOwn (.warpValue 339 1 0) K.stgs with | some (_, T) => T | none => .const 0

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

def pairHas (x : Nat) (T : SymTerm) (sf : Nat → Nat) : Bool :=
  match findOwn (.warpValue x 1 0) K.stgs, findPull (.warpValue x 0 0) K.stgs with
  | some (_, T₁), some (src, T₂) => Sol.AddConc.teq T₁ T && Sol.AddConc.teq T₂ T &&
      (List.range 256).all fun t => src t == sf t
  | _, _ => false

/-- The warp lane whose sum lane `t` loads: lane 0 of warp `4 (t / 128) + t % 4`. -/
def ldSrc (t : Nat) : Nat := 32 * (4 * (t / 128) + t % 4)

/-- The value that the shared load reads. -/
def ldV : SymTerm :=
  match findPull (.warpValue 362 2 0) K.stgs with | some (_, V) => V | none => .unknown

def ldHas : Bool :=
  match findPull (.warpValue 362 2 0) K.stgs with
  | some (src, _) => (List.range 256).all fun t => src t == ldSrc t
  | none => false

set_option maxHeartbeats 0 in
theorem shape_ok : ((List.range 5).all fun s => pairHas (site s) (Tk s) (bflySrc (2 ^ s))) = true ∧
    Sol.AddConc.teq ldV (Tk 5) = true ∧
    pairHas 363 (Uk 0) (bflySrc 1) = true ∧ pairHas 365 (Uk 1) (bflySrc 2) = true ∧
    Sol.AddConc.teq (K.out 0).val (.app2 fmulF (.app1 frcpF (.const countBits)) (Uk 2)) = true ∧ ldHas = true ∧
    envFreeT P = true ∧ P.mentions (inVars (K.stgs.map Stg.var)) = false := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs P ldV

/-- Element `c` of row `r` of `x` (row-major fp32 at byte 4096, rows of 1024): half `c % 2` of the
64-bit cell at `4096 + 4096 r + 8 (c / 2)`. -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64) (.app1 (.initCell .w64) (.const ((4096 + 4096 * r + 8 * (c / 2) : Nat) : ℤ)))

/-- Lane `l` of team `r` sums columns `4 l + k` and `512 + 4 l + k` into accumulator `k` (starting
from +0.0), then combines `(acc3 + acc1) + (acc2 + acc0)`. -/
def specP2 (j : Nat) : SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := fadd (fadd (.const 0) (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  fadd (fadd (acc 3) (acc 1)) (fadd (acc 2) (acc 0))

set_option maxHeartbeats 0 in
theorem spec_free : (List.range 256).all (fun j => envFreeT (specP2 j) &&
    !((specP2 j).mentions (inVars (K.stgs.map Stg.var)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP2_ok : (List.range 256).all (fun j => Sol.AddConc.teq (foldC (K.ceT j) P) (specP2 j)) = true := by
  decide +kernel

theorem srcFin_congr {n : Nat} {src src' : Nat → Nat} {j : Fin n} (h : src j.val = src' j.val) :
    srcFin src j = srcFin src' j := by
  unfold srcFin; simp only [h]

theorem pairHas_spec {x : Nat} {T : SymTerm} {sf : Nat → Nat} (h : pairHas x T sf = true) :
    ∃ act src, Stg.own (.warpValue x 1 0) act T ∈ K.stgs ∧ Stg.pull (.warpValue x 0 0) src T ∈ K.stgs ∧
      ∀ t < 256, src t = sf t := by
  unfold pairHas at h
  split at h
  · rename_i act T₁ src T₂ ho hp
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Sol.AddConc.eq_of_teq h1] at ho
    rw [Sol.AddConc.eq_of_teq h2] at hp
    exact ⟨act, src, findOwn_mem ho, findPull_mem hp, fun t ht => h3 t (List.mem_range.mpr ht)⟩
  · cases h

theorem specP2_env {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    (specP2 j.val).evalVal (K.envR2 L M₀ c j) M₀ = (specP2 j.val).evalVal (gridEnvV L E.ntid c j) M₀ := by
  have h := List.all_eq_true.mp spec_free j.val (List.mem_range.mpr (lt256 j))
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact evalVal_congr_P (P := inVars (K.stgs.map Stg.var)) M₀
    (fun v hv => stgEnvs_other M₀ K.stgs _ j v (by simpa [inVars] using hv)) _ h.1 h.2

theorem P_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    P.evalVal (K.envR2 L M₀ c j) M₀ = (specP2 j.val).evalVal (gridEnvV L E.ntid c j) M₀ := by
  obtain ⟨hwf, hv, hb, -⟩ := stgs_ok
  have hce := ceT_sound2 hwf hv hb hF.toK M₀ c j
  have h := List.all_eq_true.mp specP2_ok j.val (List.mem_range.mpr (lt256 j))
  rw [← foldC_eval hce P, Sol.AddConc.eq_of_teq h, specP2_env]

/-- The warp tree: stage 0 is each lane's partial sum `specP2`, stage `s+1` adds the partner's stage-`s`
value (lane `j xor 2^s` of the same warp) to lane `j`'s, partner first. -/
noncomputable def tv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => (specP2 j.val).evalVal (gridEnvV L E.ntid c j) M₀
  | s + 1, j => do faddF.evalVal (gridEnvV L E.ntid c j) M₀ (← tv L M₀ c s (srcFin (bflySrc (2 ^ s)) j)) (← tv L M₀ c s j)

theorem Tk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ j, (Tk s).evalVal (K.envR2 L M₀ c j) M₀ = tv L M₀ c s j
  | 0, _, j => P_eval hF M₀ c j
  | s + 1, hs, j => by
    obtain ⟨hwf, -⟩ := stgs_ok
    have ih := Tk_eval hF M₀ c s (by omega)
    obtain ⟨act, src, _, hp, hsrc⟩ := pairHas_spec (List.all_eq_true.mp shape_ok.1 s (List.mem_range.mpr (by omega)))
    have hpull := stgEnvs_pull M₀ hwf hp (gridEnvV L E.ntid c) j
    simp only [Tk, SymTerm.evalVal, tv]
    rw [show K.envR2 L M₀ c j (.warpValue (site s) 0 0) = _ from hpull, ← envR2, ih, ih,
      srcFin_congr (hsrc j.val (lt256 j))]
    cases tv L M₀ c s (srcFin (bflySrc (2 ^ s)) j) <;> cases tv L M₀ c s j <;> try rfl
    exact fn2_evalVal_congr M₀ rfl _ _

/-- After the barrier: stage 0 is the warp sum lane `j` loads (warp `4 (j / 128) + j % 4`'s), stage
`s+1` adds the partner's stage-`s` value (lane `j xor 2^s`) to lane `j`'s, own first. -/
noncomputable def uv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => tv L M₀ c 5 (srcFin ldSrc j)
  | s + 1, j => do faddF.evalVal (gridEnvV L E.ntid c j) M₀ (← uv L M₀ c s j) (← uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j))

theorem Uk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 2 → ∀ j, (Uk s).evalVal (K.envR2 L M₀ c j) M₀ = uv L M₀ c s j
  | 0, _, j => by
    obtain ⟨hwf, -⟩ := stgs_ok
    have hld := shape_ok.2.2.2.2.2.1
    have hV := shape_ok.2.1
    unfold ldHas at hld; unfold ldV at hV
    split at hld
    · rename_i src V hf
      rw [hf] at hV; dsimp only at hV
      simp only [List.all_eq_true, beq_iff_eq] at hld
      simp only [Uk, SymTerm.evalVal, uv]
      rw [envR2, stgEnvs_pull M₀ hwf (findPull_mem hf), ← envR2, Sol.AddConc.eq_of_teq hV,
        Tk_eval hF M₀ c 5 le_rfl, srcFin_congr (hld j.val (List.mem_range.mpr (lt256 j)))]
    · cases hld
  | s + 1, hs, j => by
    obtain ⟨hwf, -⟩ := stgs_ok
    have ih := Uk_eval hF M₀ c s (by omega)
    have hpair : pairHas (363 + 2 * s) (Uk s) (bflySrc (2 ^ s)) = true := by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · exact shape_ok.2.2.1
      · exact shape_ok.2.2.2.1
    obtain ⟨act, src, _, hp, hsrc⟩ := pairHas_spec hpair
    have hpull := stgEnvs_pull M₀ hwf hp (gridEnvV L E.ntid c) j
    simp only [Uk, SymTerm.evalVal, uv]
    rw [show K.envR2 L M₀ c j (.warpValue (363 + 2 * s) 0 0) = _ from hpull, ← envR2, ih, ih,
      srcFin_congr (hsrc j.val (lt256 j))]
    cases uv L M₀ c s j <;> cases uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j) <;> try rfl
    exact fn2_evalVal_congr M₀ rfl _ _

/-- Warp `m`'s sum: lane `32 m`'s value after the five butterflies. -/
noncomputable def W (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (m : Nat) (hm : m < 8) :
    Option (Val 𝕜) :=
  tv L M₀ c 5 ⟨32 * m, by show _ < 256; omega⟩

theorem fin_eq {j : Fin E.ntid} {k : Nat} (hk : k < 256) (h : j.val = k) : j = ⟨k, hk⟩ := Fin.ext h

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

theorem srcFin_to {src : Nat → Nat} {j : Fin E.ntid} {k : Nat} (hk : k < 256) (h : src j.val = k) :
    srcFin src j = ⟨k, hk⟩ := by
  unfold srcFin; rw [dif_pos (by rw [h]; exact hk)]; exact Fin.ext h

theorem ld_at (r a : Nat) (hr : r < 2) (ha : a < 4) :
    srcFin ldSrc (⟨128 * r + a, by show _ < 256; omega⟩ : Fin E.ntid) =
      ⟨32 * (4 * r + a), by show _ < 256; omega⟩ :=
  srcFin_to _ (by simp only [ldSrc]; omega)

theorem uv2_team {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    uv L M₀ c 2 ⟨128 * r, by show _ < 256; omega⟩ = teamVal L M₀ c r hr := by
  have hb2 : srcFin (bflySrc (2 ^ 1)) (⟨128 * r, by show _ < 256; omega⟩ : Fin E.ntid) =
      ⟨128 * r + 2, by show _ < 256; omega⟩ :=
    srcFin_to _ (by simp only [bflySrc]; rw [show 128 * r % 32 = 0 by omega]; simp; omega)
  have hb0 : srcFin (bflySrc (2 ^ 0)) (⟨128 * r, by show _ < 256; omega⟩ : Fin E.ntid) =
      ⟨128 * r + 1, by show _ < 256; omega⟩ :=
    srcFin_to _ (by simp only [bflySrc]; rw [show 128 * r % 32 = 0 by omega]; simp; omega)
  have hb02 : srcFin (bflySrc (2 ^ 0)) (⟨128 * r + 2, by show _ < 256; omega⟩ : Fin E.ntid) =
      ⟨128 * r + 3, by show _ < 256; omega⟩ :=
    srcFin_to _ (by simp only [bflySrc]; rw [show (128 * r + 2) % 32 = 2 by omega,
      show (128 * r + 2) / 32 * 32 = 128 * r by omega, show (2 : Nat) ^^^ 2 ^ 0 = 3 by decide])
  have hl0 := ld_at r 0 hr (by omega)
  simp only [Nat.add_zero] at hl0
  simp only [uv, pow_one, pow_zero] at hb2 hb0 hb02 ⊢
  rw [hb2, hb0, hb02, hl0, ld_at r 1 hr (by omega), ld_at r 2 hr (by omega), ld_at r 3 hr (by omega)]
  rfl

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
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2.2.2.1]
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
