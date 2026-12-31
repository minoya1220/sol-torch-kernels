import Sol.AMaxFinal
import Sol.FoldC3

/-!
# The 128-lane row maximum's output from four warp maxima

`amax128_f32_tree`: in any finished run on the fixed launch, output cell `65536 + 4 r` holds
`M (M (W (4 r)) (W (4 r + 1))) (M (W (4 r + 2)) (W (4 r + 3)))`, where `M a b` is the kernel's
NaN-propagating maximum (`setp.nan.f32` on `b`, then `setp.le.f32 a b` and two `selp.f32`: `b` if
`b` is NaN, else `b` if `a <= b`, else `a`; written `Cv` below) and `W m = tv 5 (32 m)` is warp `m`'s
five-step butterfly, each step `M own partner`, of the per-lane values `specP2`: four accumulators
`M (M (-inf) (x (4 l + k))) (x (512 + 4 l + k))`, combined `M (M acc0 acc2) (M acc1 acc3)`.
`specP2_ok` checks the kernel's per-lane term against it for all 256 threads. Lane 0 of each warp
stores its warp's value, and after the barrier lane `j` loads warp `4 (j / 128) + j % 4`'s.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.AMax
open Sol.Red128.Kernel (bflySrc findOwn findPull findOwn_mem findPull_mem lt256 ceT_sound2 envR2)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `setp.nan.f32` (true when either operand is NaN) and `setp.le.f32`. -/
def nanF : Fn2 := .fsetp .nan true .f32 false
def leF : Fn2 := .fsetp .le false .f32 false

/-- The kernel's NaN-propagating maximum of `a` and `b`: `b` if `b` is NaN, else `b` if `a <= b`,
else `a`. -/
def C (a b : SymTerm) : SymTerm :=
  .app3 .selp (.app2 nanF b b) b (.app3 .selp (.app2 leF a b) b a)

/-- -inf as fp32 bits. -/
def negInf : ℤ := 4286578688

/-- Lane `j`'s partial value, as the kernel's term (the first butterfly's source). -/
def P : SymTerm := match findOwn (.warpValue 179 1 0) K.stgs with | some (_, T) => T | none => .const 0

def site (s : Nat) : Nat := 179 + 5 * s

/-- The source of butterfly `s` of the warp reduction (and, for `s = 5`, the stored value). -/
def Tk : Nat → SymTerm
  | 0 => P
  | s + 1 => C (Tk s) (.var (.warpValue (site s) 0 0))

/-- After the load: the loaded value, then the two butterflies, each adding the partner's second. -/
def Uk : Nat → SymTerm
  | 0 => .var (.warpValue 217 2 0)
  | s + 1 => C (Uk s) (.var (.warpValue (218 + 5 * s) 0 0))

def pairHas (x : Nat) (T : SymTerm) (sf : Nat → Nat) : Bool :=
  match findOwn (.warpValue x 1 0) K.stgs, findPull (.warpValue x 0 0) K.stgs with
  | some (_, T₁), some (src, T₂) => Sol.AddConc.teq T₁ T && Sol.AddConc.teq T₂ T &&
      (List.range 256).all fun t => src t == sf t
  | _, _ => false

/-- The warp lane whose sum lane `t` loads: lane 0 of warp `4 (t / 128) + t % 4`. -/
def ldSrc (t : Nat) : Nat := 32 * (4 * (t / 128) + t % 4)

/-- The value that the shared load reads. -/
def ldV : SymTerm :=
  match findPull (.warpValue 217 2 0) K.stgs with | some (_, V) => V | none => .unknown

def ldHas : Bool :=
  match findPull (.warpValue 217 2 0) K.stgs with
  | some (src, _) => (List.range 256).all fun t => src t == ldSrc t
  | none => false

set_option maxHeartbeats 0 in
theorem shape_ok : ((List.range 5).all fun s => pairHas (site s) (Tk s) (bflySrc (2 ^ s))) = true ∧
    Sol.AddConc.teq ldV (Tk 5) = true ∧
    pairHas 218 (Uk 0) (bflySrc 1) = true ∧ pairHas 223 (Uk 1) (bflySrc 2) = true ∧
    Sol.AddConc.teq (K.out 0).val (Uk 2) = true ∧ ldHas = true ∧
    envFreeT P = true ∧ P.mentions (inVars (K.stgs.map Stg.var)) = false := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs P ldV

/-- Element `c` of row `r` of `x` (row-major fp32 at byte 4096, rows of 1024): half `c % 2` of the
64-bit cell at `4096 + 4096 r + 8 (c / 2)`. -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64) (.app1 (.initCell .w64) (.const ((4096 + 4096 * r + 8 * (c / 2) : Nat) : ℤ)))

/-- Lane `l` of team `r` takes the maximum of columns `4 l + k` and then `512 + 4 l + k` into
accumulator `k` (starting from -inf), then combines `M (M acc0 acc2) (M acc1 acc3)`. -/
def specP2 (j : Nat) : SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := C (C (.const negInf) (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  C (C (acc 0) (acc 2)) (C (acc 1) (acc 3))

set_option maxHeartbeats 0 in
theorem spec_free : (List.range 256).all (fun j => envFreeT (specP2 j) &&
    !((specP2 j).mentions (inVars (K.stgs.map Stg.var)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP2_ok : (List.range 256).all (fun j => Sol.AddConc.teq (foldC3 (K.ceT j) P) (specP2 j)) = true := by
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
  rw [← foldC3_eval hce P, Sol.AddConc.eq_of_teq h, specP2_env]

/-- `C`'s value from its operands' values. -/
def Cv (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a b : Option (Val 𝕜)) : Option (Val 𝕜) := do
  let c₁ ← (do let u ← b; let w ← b; nanF.evalVal e M₀ u w)
  if c₁ = .int 1 then b else do
    let c₂ ← (do let u ← a; let w ← b; leF.evalVal e M₀ u w)
    if c₂ = .int 1 then b else a

theorem C_eval (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x y : SymTerm) :
    (C x y).evalVal e M₀ = Cv e M₀ (x.evalVal e M₀) (y.evalVal e M₀) := rfl

theorem Cv_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a b : Option (Val 𝕜)) :
    Cv e₁ M₀ a b = Cv e₂ M₀ a b := by
  have h1 : ∀ u w : Val 𝕜, nanF.evalVal e₁ M₀ u w = nanF.evalVal e₂ M₀ u w :=
    fun u w => fn2_evalVal_congr M₀ rfl u w
  have h2 : ∀ u w : Val 𝕜, leF.evalVal e₁ M₀ u w = leF.evalVal e₂ M₀ u w :=
    fun u w => fn2_evalVal_congr M₀ rfl u w
  simp only [Cv, h1, h2]

/-- The warp tree: stage 0 is each lane's partial sum `specP2`, stage `s+1` adds the partner's stage-`s`
value (lane `j xor 2^s` of the same warp) to lane `j`'s, partner first. -/
noncomputable def tv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => (specP2 j.val).evalVal (gridEnvV L E.ntid c j) M₀
  | s + 1, j => Cv (gridEnvV L E.ntid c j) M₀ (tv L M₀ c s j) (tv L M₀ c s (srcFin (bflySrc (2 ^ s)) j))

theorem Tk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ j, (Tk s).evalVal (K.envR2 L M₀ c j) M₀ = tv L M₀ c s j
  | 0, _, j => P_eval hF M₀ c j
  | s + 1, hs, j => by
    obtain ⟨hwf, -⟩ := stgs_ok
    have ih := Tk_eval hF M₀ c s (by omega)
    obtain ⟨act, src, _, hp, hsrc⟩ := pairHas_spec (List.all_eq_true.mp shape_ok.1 s (List.mem_range.mpr (by omega)))
    have hpull := stgEnvs_pull M₀ hwf hp (gridEnvV L E.ntid c) j
    simp only [Tk, tv, C_eval, SymTerm.evalVal]
    rw [show K.envR2 L M₀ c j (.warpValue (site s) 0 0) = _ from hpull, ← envR2, ih, ih,
      srcFin_congr (hsrc j.val (lt256 j))]
    exact Cv_congr _ _ M₀ _ _

/-- After the barrier: stage 0 is the warp sum lane `j` loads (warp `4 (j / 128) + j % 4`'s), stage
`s+1` adds the partner's stage-`s` value (lane `j xor 2^s`) to lane `j`'s, own first. -/
noncomputable def uv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => tv L M₀ c 5 (srcFin ldSrc j)
  | s + 1, j => Cv (gridEnvV L E.ntid c j) M₀ (uv L M₀ c s j) (uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j))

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
    have hpair : pairHas (218 + 5 * s) (Uk s) (bflySrc (2 ^ s)) = true := by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · exact shape_ok.2.2.1
      · exact shape_ok.2.2.2.1
    obtain ⟨act, src, _, hp, hsrc⟩ := pairHas_spec hpair
    have hpull := stgEnvs_pull M₀ hwf hp (gridEnvV L E.ntid c) j
    simp only [Uk, uv, C_eval, SymTerm.evalVal]
    rw [show K.envR2 L M₀ c j (.warpValue (218 + 5 * s) 0 0) = _ from hpull, ← envR2, ih, ih,
      srcFin_congr (hsrc j.val (lt256 j))]
    exact Cv_congr _ _ M₀ _ _

/-- Warp `m`'s sum: lane `32 m`'s value after the five butterflies. -/
noncomputable def W (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (m : Nat) (hm : m < 8) :
    Option (Val 𝕜) :=
  tv L M₀ c 5 ⟨32 * m, by show _ < 256; omega⟩

theorem fin_eq {j : Fin E.ntid} {k : Nat} (hk : k < 256) (h : j.val = k) : j = ⟨k, hk⟩ := Fin.ext h

/-- Team `r`'s value: `M (M (W (4 r)) (W (4 r + 1))) (M (W (4 r + 2)) (W (4 r + 3)))`, `M` the
kernel's NaN-propagating maximum. -/
noncomputable def teamVal (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    Option (Val 𝕜) :=
  let e := gridEnvV L E.ntid c ⟨128 * r, by show _ < 256; omega⟩
  let e2 := gridEnvV L E.ntid c ⟨128 * r + 2, by show _ < 256; omega⟩
  Cv e M₀ (Cv e M₀ (W L M₀ c (4 * r) (by omega)) (W L M₀ c (4 * r + 1) (by omega)))
    (Cv e2 M₀ (W L M₀ c (4 * r + 2) (by omega)) (W L M₀ c (4 * r + 3) (by omega)))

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

theorem amax128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, teamVal L M₀ (c0 hF) r hr = some u → Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := amax128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2.2.2.1, Uk_eval hF M₀ (c0 hF) 2 le_rfl, uv2_team M₀ (c0 hF) r hr]
  exact hu

end Sol.AMax

#print axioms Sol.AMax.amax128_f32_tree
