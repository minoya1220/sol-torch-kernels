import Sol.NInfFinal
import Sol.Red128Tree

/-!
# The 128-lane infinity norm's output from four warp maxima

`norminf128_f32_tree`: `AMaxTree`'s statement for the `norm_inf` kernel, which applies `abs.f32` to
each element and starts its accumulators at +0.0. Output cell `65536 + 4 r` holds
`M (M (W (4 r)) (W (4 r + 1))) (M (W (4 r + 2)) (W (4 r + 3)))`, where `M a b` is the kernel's
NaN-propagating maximum (`b` if `b` is NaN, else `b` if `a <= b`, else `a`; `Cv` below) and
`W m = tv 5 (32 m)` is warp `m`'s five-step butterfly, each step `M own partner`, of the per-lane
values `specP2`: four accumulators `M (M (+0.0) |x (4 l + k)|) |x (512 + 4 l + k)|`, combined
`M (M acc0 acc2) (M acc1 acc3)`.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.NInf
open Sol.Red128.Kernel (bflySrc ldSrc xel envR2 chain_eval lane_eval pulls_eval team_src)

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

/-- The kernel's `abs.f32`. -/
def fabsF : Fn1 := .fun1 .abs { rnd := none, ftz := false, sat := false, approx := false, full := false } .f32

def fabs (x : SymTerm) : SymTerm := .app1 fabsF x

/-- Lane `j`'s partial value, as the kernel's term (the first butterfly's source). -/
def P : SymTerm := K.sent 183

def site (s : Nat) : Nat := 183 + 5 * s

/-- The source of butterfly `s` of the warp reduction (and, for `s = 5`, the stored value). -/
def Tk : Nat → SymTerm
  | 0 => P
  | s + 1 => C (Tk s) (.var (.warpValue (site s) 0 0))

/-- After the load: the loaded value, then the two butterflies, each adding the partner's second. -/
def Uk : Nat → SymTerm
  | 0 => .var (.warpValue 221 2 0)
  | s + 1 => C (Uk s) (.var (.warpValue (222 + 5 * s) 0 0))

set_option maxHeartbeats 0 in
theorem shape_ok : K.chain 5 site Tk = true ∧ K.pulls (.warpValue 221 2 0) (Tk 5) ldSrc = true ∧
    K.chain 2 (fun s => 222 + 5 * s) Uk = true ∧ Sol.AddConc.teq (K.out 0).val (Uk 2) = true ∧
    K.closedAt (fun _ => P) 0 = true := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs P

/-- Lane `l` of team `r` takes the maximum of `|x|` over columns `4 l + k` and then `512 + 4 l + k`
into accumulator `k` (starting from +0.0), then combines `M (M acc0 acc2) (M acc1 acc3)`. -/
def specP2 (j : Nat) : SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := C (C (.const 0) (fabs (xel r (4 * l + k)))) (fabs (xel r (512 + 4 * l + k)))
  C (C (acc 0) (acc 2)) (C (acc 1) (acc 3))

set_option maxHeartbeats 0 in
theorem spec_free : (List.range 256).all (K.closedAt specP2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP2_ok : (List.range 256).all (fun j => Sol.AddConc.teq (foldC3 (K.ceT j) P) (specP2 j)) = true := by
  decide +kernel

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
    ∀ s, s ≤ 5 → ∀ j, (Tk s).evalVal (K.envR2 L M₀ c j) M₀ = tv L M₀ c s j :=
  chain_eval ok M₀ c shape_ok.1 (lane_eval ok hF.toK M₀ c specP2_ok spec_free) fun s j h h' => by
    simp only [Tk, tv, C_eval, SymTerm.evalVal, h, h']
    exact Cv_congr _ _ M₀ _ _

/-- After the barrier: stage 0 is the warp sum lane `j` loads (warp `4 (j / 128) + j % 4`'s), stage
`s+1` adds the partner's stage-`s` value (lane `j xor 2^s`) to lane `j`'s, own first. -/
noncomputable def uv (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) : Nat → Fin E.ntid → Option (Val 𝕜)
  | 0, j => tv L M₀ c 5 (srcFin ldSrc j)
  | s + 1, j => Cv (gridEnvV L E.ntid c j) M₀ (uv L M₀ c s j) (uv L M₀ c s (srcFin (bflySrc (2 ^ s)) j))

theorem Uk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 2 → ∀ j, (Uk s).evalVal (K.envR2 L M₀ c j) M₀ = uv L M₀ c s j :=
  chain_eval ok M₀ c shape_ok.2.2.1
    (fun j => (pulls_eval ok M₀ c shape_ok.2.1 j).trans (Tk_eval hF M₀ c 5 le_rfl _)) fun s j h h' => by
    simp only [Uk, uv, C_eval, SymTerm.evalVal, h, h']
    exact Cv_congr _ _ M₀ _ _

/-- Warp `m`'s sum: lane `32 m`'s value after the five butterflies. -/
noncomputable def W (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (m : Nat) (hm : m < 8) :
    Option (Val 𝕜) :=
  tv L M₀ c 5 ⟨32 * m, by show _ < 256; omega⟩

/-- Team `r`'s value: `M (M (W (4 r)) (W (4 r + 1))) (M (W (4 r + 2)) (W (4 r + 3)))`, `M` the
kernel's NaN-propagating maximum. -/
noncomputable def teamVal (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    Option (Val 𝕜) :=
  let e := gridEnvV L E.ntid c ⟨128 * r, by show _ < 256; omega⟩
  let e2 := gridEnvV L E.ntid c ⟨128 * r + 2, by show _ < 256; omega⟩
  Cv e M₀ (Cv e M₀ (W L M₀ c (4 * r) (by omega)) (W L M₀ c (4 * r + 1) (by omega)))
    (Cv e2 M₀ (W L M₀ c (4 * r + 2) (by omega)) (W L M₀ c (4 * r + 3) (by omega)))

theorem uv2_team {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    uv L M₀ c 2 ⟨128 * r, by show _ < 256; omega⟩ = teamVal L M₀ c r hr := by
  obtain ⟨b1, b0, b2, l0, l1, l2, l3⟩ := team_src (K := K) r hr
  simp only [uv]
  rw [b1, b0, b2, l0, l1, l2, l3]; rfl

theorem norminf128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, teamVal L M₀ (c0 hF) r hr = some u → Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := norminf128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2.2.1, Uk_eval hF M₀ (c0 hF) 2 le_rfl, uv2_team M₀ (c0 hF) r hr]
  exact hu

end Sol.NInf

#print axioms Sol.NInf.norminf128_f32_tree
