import Sol.AGTreeChk

/-!
# The 128-lane row argmax: the output as the kernel's merge tree

`argmax128_f32_tree` states the output through the value-level merges `m0`, `mL`, `mA`, `mB` and
the compiler's last merge `mF` (`Sol.AGTreeChk` describes them and checks the kernel's named values
against them). `mF_eq` shows that `mF` picks `mB`'s index whenever the comparisons give predicate
values.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.AG
open Sol.Red128.Kernel (bflySrc findOwn findPull findOwn_mem findPull_mem lt256 ceT_sound2 envR2)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

attribute [local irreducible] Sol.Red128.Kernel.stgs

/-! ## The merges on values -/

/-- A two-operand function of two values, operands evaluated first to last. -/
def ap2 (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (f : Fn2) (A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  let u ← A; let w ← B; f.evalVal e M₀ u w

/-- `selp`: `A` where the condition is 1, else `B`. -/
def selV (C A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  if (← C) = .int 1 then A else B

def cond0V (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ fnanU x x)
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ fgt x (some (.int negInf))) (ap2 e M₀ feq x (some (.int negInf))))

def condLV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia x c : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt c ia))
      (ap2 e M₀ fnanU x x))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ fgt x a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt c ia) (ap2 e M₀ feq x a)))

def condAV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ ilt ib ia) (ap2 e M₀ fnum a a)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ fgt b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt ib ia) (ap2 e M₀ feq b a)))

def condBV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt ib ia)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ fgt b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ feq b a) (ap2 e M₀ ilt ib ia)))

/-- A (value, index) state. -/
abbrev St (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] := Option (Val 𝕜) × Option (Val 𝕜)

/-- The first step: column `c`'s value `x` against (-inf, int32 max). -/
def m0 (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : Option (Val 𝕜)) (c : ℤ) : St 𝕜 :=
  (selV (cond0V e M₀ x) x (some (.int negInf)), selV (cond0V e M₀ x) (some (.int c)) (some (.int intMax)))

/-- The second step: column `c`'s value `x` against state `s`. -/
def mL (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s : St 𝕜) (x : Option (Val 𝕜)) (c : ℤ) : St 𝕜 :=
  (selV (condLV e M₀ s.1 s.2 x (some (.int c))) x s.1,
    selV (condLV e M₀ s.1 s.2 x (some (.int c))) (some (.int c)) s.2)

/-- State `t` merged into state `s`, code site A. -/
def mA (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) : St 𝕜 :=
  (selV (condAV e M₀ s.1 s.2 t.1 t.2) t.1 s.1, selV (condAV e M₀ s.1 s.2 t.1 t.2) t.2 s.2)

/-- State `t` merged into state `s`, code site B. -/
def mB (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) : St 𝕜 :=
  (selV (condBV e M₀ s.1 s.2 t.1 t.2) t.1 s.1, selV (condBV e M₀ s.1 s.2 t.1 t.2) t.2 s.2)

/-! ## The terms evaluate to the merges -/

theorem slot0_eval (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (j k : Nat) :
    ((slotT j k 0 false).evalVal e M₀, (slotT j k 0 true).evalVal e M₀) =
      m0 e M₀ ((xel (j / 128) (4 * (j % 128) + k)).evalVal e M₀) ((4 * (j % 128) + k : Nat) : ℤ) := rfl

theorem slot1_eval (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (j k : Nat) :
    ((slotT j k 1 false).evalVal e M₀, (slotT j k 1 true).evalVal e M₀) =
      mL e M₀ ((lv (vsite k) 0).evalVal e M₀, (lv (isite k) 0).evalVal e M₀)
        ((xel (j / 128) (512 + 4 * (j % 128) + k)).evalVal e M₀) ((512 + 4 * (j % 128) + k : Nat) : ℤ) := rfl

theorem mrgA_eval (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (k₁ k₂ : Nat) :
    ((mrgAT k₁ k₂ false).evalVal e M₀, (mrgAT k₁ k₂ true).evalVal e M₀) =
      mA e M₀ ((lv (vsite k₁) 1).evalVal e M₀, (lv (isite k₁) 1).evalVal e M₀)
        ((lv (vsite k₂) 1).evalVal e M₀, (lv (isite k₂) 1).evalVal e M₀) := rfl

theorem mrgB_eval (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia b ib : SymTerm) :
    ((mrgBT a ia b ib false).evalVal e M₀, (mrgBT a ia b ib true).evalVal e M₀) =
      mB e M₀ (a.evalVal e M₀, ia.evalVal e M₀) (b.evalVal e M₀, ib.evalVal e M₀) := rfl

/-! ## The merges do not read the valuation -/

theorem ap2_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {f : Fn2} (hf : fn2EnvFree f = true)
    (A B : Option (Val 𝕜)) : ap2 e₁ M₀ f A B = ap2 e₂ M₀ f A B := by
  simp only [ap2, fn2_evalVal_congr (e₁ := e₁) (e₂ := e₂) M₀ hf]

theorem mB_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) :
    mB e₁ M₀ s t = mB e₂ M₀ s t := by
  simp only [mB, condBV, ap2_congr e₁ e₂ M₀ (f := .pbin .or) rfl, ap2_congr e₁ e₂ M₀ (f := .pbin .and) rfl,
    ap2_congr e₁ e₂ M₀ (f := fnanU) rfl, ap2_congr e₁ e₂ M₀ (f := fnum) rfl, ap2_congr e₁ e₂ M₀ (f := fgt) rfl,
    ap2_congr e₁ e₂ M₀ (f := feq) rfl, ap2_congr e₁ e₂ M₀ (f := ilt) rfl]

theorem mA_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) :
    mA e₁ M₀ s t = mA e₂ M₀ s t := by
  simp only [mA, condAV, ap2_congr e₁ e₂ M₀ (f := .pbin .or) rfl, ap2_congr e₁ e₂ M₀ (f := .pbin .and) rfl,
    ap2_congr e₁ e₂ M₀ (f := fnanU) rfl, ap2_congr e₁ e₂ M₀ (f := fnum) rfl, ap2_congr e₁ e₂ M₀ (f := fgt) rfl,
    ap2_congr e₁ e₂ M₀ (f := feq) rfl, ap2_congr e₁ e₂ M₀ (f := ilt) rfl]

theorem mL_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s : St 𝕜) (x : Option (Val 𝕜)) (c : ℤ) :
    mL e₁ M₀ s x c = mL e₂ M₀ s x c := by
  simp only [mL, condLV, ap2_congr e₁ e₂ M₀ (f := .pbin .or) rfl, ap2_congr e₁ e₂ M₀ (f := .pbin .and) rfl,
    ap2_congr e₁ e₂ M₀ (f := fnanU) rfl, ap2_congr e₁ e₂ M₀ (f := fnum) rfl, ap2_congr e₁ e₂ M₀ (f := fgt) rfl,
    ap2_congr e₁ e₂ M₀ (f := feq) rfl, ap2_congr e₁ e₂ M₀ (f := ilt) rfl]

theorem m0_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : Option (Val 𝕜)) (c : ℤ) :
    m0 e₁ M₀ x c = m0 e₂ M₀ x c := by
  simp only [m0, cond0V, ap2_congr e₁ e₂ M₀ (f := .pbin .or) rfl,
    ap2_congr e₁ e₂ M₀ (f := fnanU) rfl, ap2_congr e₁ e₂ M₀ (f := fgt) rfl,
    ap2_congr e₁ e₂ M₀ (f := feq) rfl]

theorem xel_congr (e₁ e₂ : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (r c : Nat) :
    (xel r c).evalVal e₁ M₀ = (xel r c).evalVal e₂ M₀ := by
  unfold xel; split <;> rfl

/-! ## The spec -/

/-- No valuation: the merges and the inputs read none. -/
def e0 : Var → Option (Val 𝕜) := fun _ => none

/-- Column `c` of row `r`. -/
def xv (M₀ : Mem 𝕜) (r c : Nat) : Option (Val 𝕜) := (xel r c).evalVal e0 M₀

/-- Lane `j`'s state before the butterflies. -/
def laneSt (M₀ : Mem 𝕜) (j : Nat) : St 𝕜 :=
  let r := j / 128
  let l := j % 128
  let s1 (k : Nat) : St 𝕜 :=
    mL e0 M₀ (m0 e0 M₀ (xv M₀ r (4 * l + k)) ((4 * l + k : Nat) : ℤ)) (xv M₀ r (512 + 4 * l + k))
      ((512 + 4 * l + k : Nat) : ℤ)
  mB e0 M₀ (mA e0 M₀ (s1 0) (s1 2)) (mA e0 M₀ (s1 1) (s1 3))

/-- The warp tree: stage `s + 1` merges lane `j xor 2^s`'s stage-`s` state into lane `j`'s. -/
def tv (M₀ : Mem 𝕜) : Nat → Fin E.ntid → St 𝕜
  | 0, j => laneSt M₀ j.val
  | s + 1, j => mB e0 M₀ (tv M₀ s j) (tv M₀ s (srcFin (bflySrc (2 ^ s)) j))

/-- After the barrier: the state lane `j` loads, then two butterflies. -/
def uv (M₀ : Mem 𝕜) : Nat → Fin E.ntid → St 𝕜
  | 0, j => tv M₀ 5 (srcFin ldSrc j)
  | s + 1, j => mB e0 M₀ (uv M₀ s j) (uv M₀ s (srcFin (bflySrc (2 ^ s)) j))

/-- The compiler's last merge, index only: `(b, ib)` into `(a, ia)` (code site F). -/
def mF (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) : Option (Val 𝕜) :=
  let f1 := selV (ap2 e M₀ feq t.1 s.1) (selV (ap2 e M₀ ilt t.2 s.2) t.2 s.2) s.2
  let f2 := selV (ap2 e M₀ fgt t.1 s.1) t.2 f1
  selV (ap2 e M₀ fnanU t.1 t.1) (selV (ap2 e M₀ fnum s.1 s.1) t.2 (selV (ap2 e M₀ ilt t.2 s.2) t.2 f2)) f2

/-- Team `r`'s final index (lane `128 r`'s): the last merge of `uv 1` with lane `128 r + 2`'s. -/
def team (M₀ : Mem 𝕜) (r : Nat) (hr : r < 2) : Option (Val 𝕜) :=
  let j : Fin E.ntid := ⟨128 * r, by show _ < 256; omega⟩
  mF e0 M₀ (uv M₀ 1 j) (uv M₀ 1 (srcFin (bflySrc 2) j))


/-! ## The run's values are the spec's -/

theorem own_val {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid)
    {v : Var} (hv : v ∈ specVars) :
    K.envR2 L M₀ c j v = (expT j.val v).evalVal (K.envR2 L M₀ c j) M₀ := by
  obtain ⟨hwf, hvars, hb, -⟩ := stgs_ok
  have hce := ceT_sound2 hwf hvars hb hF M₀ c j
  have h := List.all_eq_true.mp (List.all_eq_true.mp lets_ok j.val (List.mem_range.mpr (lt256 j))) v hv
  unfold ownHas at h
  split at h
  · rename_i act T hf
    simp only [Bool.and_eq_true] at h
    obtain ⟨hact, hteq⟩ := h
    rw [envR2, stgEnvs_own M₀ hwf (findOwn_mem hf), if_pos hact, ← envR2, ← foldC3_eval hce T,
      Sol.AddConc.eq_of_teq hteq]
  · cases h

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

/-- A shuffle's incoming value is its source term at the partner lane. -/
theorem pull_val {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) {x : Nat}
    {T : SymTerm} {sf : Nat → Nat} (h : pairHas x T sf = true) :
    K.envR2 L M₀ c j (.warpValue x 0 0) = T.evalVal (K.envR2 L M₀ c (srcFin sf j)) M₀ := by
  obtain ⟨hwf, -⟩ := stgs_ok
  obtain ⟨_, src, _, hp, hsrc⟩ := pairHas_spec h
  rw [envR2, stgEnvs_pull M₀ hwf hp, ← envR2, srcFin_congr (hsrc j.val (lt256 j))]

/-- A shared load's value is the stored term at lane `ldSrc j`. -/
theorem ld_val {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) {x : Nat}
    {V : SymTerm} (h : ldHas x V = true) :
    K.envR2 L M₀ c j (.warpValue x 2 0) = V.evalVal (K.envR2 L M₀ c (srcFin ldSrc j)) M₀ := by
  obtain ⟨hwf, -⟩ := stgs_ok
  unfold ldHas at h
  split at h
  · rename_i src V₁ hf
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Sol.AddConc.eq_of_teq h1] at hf
    rw [envR2, stgEnvs_pull M₀ hwf (findPull_mem hf), ← envR2,
      srcFin_congr (h2 j.val (List.mem_range.mpr (lt256 j)))]
  · cases h

/-- Lane `j`'s state after the four slots and their merges. -/
theorem lane_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    (K.envR2 L M₀ c j (.warpValue 253 4 0), K.envR2 L M₀ c j (.warpValue 254 4 0)) = laneSt M₀ j.val := by
  have hv := fun (v : Var) (h : v ∈ specVars) => own_val hF M₀ c j h
  have S0 : ∀ k, k < 4 → (K.envR2 L M₀ c j (.warpValue (vsite k) 4 0), K.envR2 L M₀ c j (.warpValue (isite k) 4 0)) =
      m0 e0 M₀ (xv M₀ (j.val / 128) (4 * (j.val % 128) + k)) ((4 * (j.val % 128) + k : Nat) : ℤ) := by
    intro k hk
    have x1 : expT j.val (.warpValue (vsite k) 4 0) = slotT j.val k 0 false := by interval_cases k <;> rfl
    have x2 : expT j.val (.warpValue (isite k) 4 0) = slotT j.val k 0 true := by interval_cases k <;> rfl
    rw [hv _ (by interval_cases k <;> decide), hv (.warpValue (isite k) 4 0) (by interval_cases k <;> decide),
      x1, x2, slot0_eval, m0_congr _ e0, xel_congr _ e0]; rfl
  have S1 : ∀ k, k < 4 → (K.envR2 L M₀ c j (.warpValue (vsite k) 4 1), K.envR2 L M₀ c j (.warpValue (isite k) 4 1)) =
      mL e0 M₀ (m0 e0 M₀ (xv M₀ (j.val / 128) (4 * (j.val % 128) + k)) ((4 * (j.val % 128) + k : Nat) : ℤ))
        (xv M₀ (j.val / 128) (512 + 4 * (j.val % 128) + k)) ((512 + 4 * (j.val % 128) + k : Nat) : ℤ) := by
    intro k hk
    have x1 : expT j.val (.warpValue (vsite k) 4 1) = slotT j.val k 1 false := by interval_cases k <;> rfl
    have x2 : expT j.val (.warpValue (isite k) 4 1) = slotT j.val k 1 true := by interval_cases k <;> rfl
    rw [hv _ (by interval_cases k <;> decide), hv (.warpValue (isite k) 4 1) (by interval_cases k <;> decide),
      x1, x2, slot1_eval, mL_congr _ e0, xel_congr _ e0]
    show mL e0 M₀ (K.envR2 L M₀ c j (.warpValue (vsite k) 4 0), K.envR2 L M₀ c j (.warpValue (isite k) 4 0)) _ _ = _
    rw [S0 k hk]; rfl
  have A : ∀ k₁ k₂, (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 1 ∧ k₂ = 3) →
      (K.envR2 L M₀ c j (.warpValue (229 + 12 * k₁) 4 0), K.envR2 L M₀ c j (.warpValue (230 + 12 * k₁) 4 0)) =
      mA e0 M₀ (K.envR2 L M₀ c j (.warpValue (vsite k₁) 4 1), K.envR2 L M₀ c j (.warpValue (isite k₁) 4 1))
        (K.envR2 L M₀ c j (.warpValue (vsite k₂) 4 1), K.envR2 L M₀ c j (.warpValue (isite k₂) 4 1)) := by
    intro k₁ k₂ hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [hv _ (by decide), hv _ (by decide)]
      rw [show expT j.val _ = mrgAT _ _ false from rfl, show expT j.val _ = mrgAT _ _ true from rfl,
        mrgA_eval, mA_congr _ e0]; rfl
  have B : (K.envR2 L M₀ c j (.warpValue 253 4 0), K.envR2 L M₀ c j (.warpValue 254 4 0)) =
      mB e0 M₀ (K.envR2 L M₀ c j (.warpValue 229 4 0), K.envR2 L M₀ c j (.warpValue 230 4 0))
        (K.envR2 L M₀ c j (.warpValue 241 4 0), K.envR2 L M₀ c j (.warpValue 242 4 0)) := by
    rw [hv _ (by decide), hv _ (by decide)]
    rw [show expT j.val (.warpValue 253 4 0) = mrgBT (lv 229 0) (lv 230 0) (lv 241 0) (lv 242 0) false from rfl,
      show expT j.val (.warpValue 254 4 0) = mrgBT (lv 229 0) (lv 230 0) (lv 241 0) (lv 242 0) true from rfl,
      mrgB_eval, mB_congr _ e0]; rfl
  rw [B]
  have a0 := A 0 2 (Or.inl ⟨rfl, rfl⟩)
  have a1 := A 1 3 (Or.inr ⟨rfl, rfl⟩)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at a0 a1
  rw [a0, show (241 : Nat) = 229 + 12 from rfl, show (242 : Nat) = 230 + 12 from rfl, a1]
  have s0 := S1 0 (by decide)
  have s1 := S1 1 (by decide)
  have s2 := S1 2 (by decide)
  have s3 := S1 3 (by decide)
  simp only [vsite, isite, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at s0 s1 s2 s3 ⊢
  rw [s0, s1, s2, s3]
  rfl


/-- The warp butterflies: stage `t`'s state at lane `j`. -/
theorem T_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ t, t ≤ 5 → ∀ j : Fin E.ntid,
      (K.envR2 L M₀ c j (.warpValue (253 + 14 * t) 4 0), K.envR2 L M₀ c j (.warpValue (254 + 14 * t) 4 0)) =
        tv M₀ t j
  | 0, _, j => lane_eval hF M₀ c j
  | t + 1, ht, j => by
    have ih := T_eval hF M₀ c t (by omega)
    have ht5 : t < 5 := by omega
    have hx := (List.all_eq_true.mp xchg_ok.1 t (List.mem_range.mpr (by omega)))
    simp only [Bool.and_eq_true] at hx
    have hv := fun (v : Var) (h : v ∈ specVars) => own_val hF M₀ c j h
    have hmem : ∀ k, k < 2 → Var.warpValue (253 + 14 * (t + 1) + k) 4 0 ∈ specVars := by
      intro k hk; interval_cases t <;> interval_cases k <;> decide
    have e1 := hv _ (hmem 0 (by omega))
    have e2 := hv _ (hmem 1 (by omega))
    have x1 : expT j.val (.warpValue (253 + 14 * (t + 1) + 0) 4 0) =
        mrgBT (lv (253 + 14 * t) 0) (lv (254 + 14 * t) 0) (pl (255 + 14 * t)) (pl (256 + 14 * t)) false := by
      interval_cases t <;> rfl
    have x2 : expT j.val (.warpValue (253 + 14 * (t + 1) + 1) 4 0) =
        mrgBT (lv (253 + 14 * t) 0) (lv (254 + 14 * t) 0) (pl (255 + 14 * t)) (pl (256 + 14 * t)) true := by
      interval_cases t <;> rfl
    rw [x1] at e1; rw [x2] at e2
    rw [show 253 + 14 * (t + 1) = 253 + 14 * (t + 1) + 0 from rfl,
      show 254 + 14 * (t + 1) = 253 + 14 * (t + 1) + 1 by omega, e1, e2, mrgB_eval, mB_congr _ e0]
    show mB e0 M₀ (K.envR2 L M₀ c j (.warpValue (253 + 14 * t) 4 0), K.envR2 L M₀ c j (.warpValue (254 + 14 * t) 4 0))
      (K.envR2 L M₀ c j (.warpValue (255 + 14 * t) 0 0), K.envR2 L M₀ c j (.warpValue (256 + 14 * t) 0 0)) = _
    rw [pull_val M₀ c j hx.1, pull_val M₀ c j hx.2]
    show mB e0 M₀ _ (K.envR2 L M₀ c _ (.warpValue (253 + 14 * t) 4 0), K.envR2 L M₀ c _ (.warpValue (254 + 14 * t) 4 0)) = _
    rw [ih j, ih]
    rfl

/-- After the barrier: the loaded state and the butterfly with lane `j xor 1`. -/
theorem U_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    (K.envR2 L M₀ c j (.warpValue 339 2 0), K.envR2 L M₀ c j (.warpValue 340 2 0)) = uv M₀ 0 j ∧
    (K.envR2 L M₀ c j (.warpValue 353 4 0), K.envR2 L M₀ c j (.warpValue 354 4 0)) = uv M₀ 1 j := by
  obtain ⟨-, hl0, hl1, hp2, hp3, -⟩ := xchg_ok
  have L0 : ∀ j : Fin E.ntid,
      (K.envR2 L M₀ c j (.warpValue 339 2 0), K.envR2 L M₀ c j (.warpValue 340 2 0)) = uv M₀ 0 j := by
    intro j
    rw [ld_val M₀ c j hl0, ld_val M₀ c j hl1]
    exact T_eval hF M₀ c 5 le_rfl _
  refine ⟨L0 j, ?_⟩
  rw [own_val hF M₀ c j (v := .warpValue 353 4 0) (by decide), own_val hF M₀ c j (v := .warpValue 354 4 0) (by decide),
    show expT j.val (.warpValue 353 4 0) = mrgBT (ldv 339) (ldv 340) (pl 341) (pl 342) false from rfl,
    show expT j.val (.warpValue 354 4 0) = mrgBT (ldv 339) (ldv 340) (pl 341) (pl 342) true from rfl,
    mrgB_eval, mB_congr _ e0]
  show mB e0 M₀ (K.envR2 L M₀ c j (.warpValue 339 2 0), K.envR2 L M₀ c j (.warpValue 340 2 0))
    (K.envR2 L M₀ c j (.warpValue 341 0 0), K.envR2 L M₀ c j (.warpValue 342 0 0)) = _
  rw [pull_val M₀ c j hp2, pull_val M₀ c j hp3]
  show mB e0 M₀ _ (K.envR2 L M₀ c _ (.warpValue 339 2 0), K.envR2 L M₀ c _ (.warpValue 340 2 0)) = _
  rw [L0 j, L0]
  rfl

theorem sel_ev (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (C A B : SymTerm) :
    (sel C A B).evalVal e M₀ = selV (C.evalVal e M₀) (A.evalVal e M₀) (B.evalVal e M₀) := rfl
theorem app2_ev (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (f : Fn2) (A B : SymTerm) :
    (SymTerm.app2 f A B).evalVal e M₀ = ap2 e M₀ f (A.evalVal e M₀) (B.evalVal e M₀) := rfl
theorem var_ev (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (v : Var) : (SymTerm.var v).evalVal e M₀ = e v := rfl

/-- The last merge's index at lane `j`. -/
theorem F_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (j : Fin E.ntid) :
    K.envR2 L M₀ c j (.warpValue 367 4 0) = mF e0 M₀ (uv M₀ 1 j) (uv M₀ 1 (srcFin (bflySrc 2) j)) := by
  obtain ⟨-, -, -, -, -, hp6, hp7, -⟩ := xchg_ok
  have hv := fun (v : Var) (h : v ∈ specVars) => own_val hF M₀ c j h
  have hU := Prod.mk.inj (U_eval hF M₀ c j).2
  have hU' := Prod.mk.inj (U_eval hF M₀ c (srcFin (bflySrc 2) j)).2
  have eb : K.envR2 L M₀ c j (.warpValue 355 0 0) = (uv M₀ 1 (srcFin (bflySrc 2) j)).1 := by
    rw [pull_val M₀ c j hp6]; exact hU'.1
  have eib : K.envR2 L M₀ c j (.warpValue 356 0 0) = (uv M₀ 1 (srcFin (bflySrc 2) j)).2 := by
    rw [pull_val M₀ c j hp7]; exact hU'.2
  rw [hv (.warpValue 367 4 0) (by decide)]
  simp only [show expT j.val (.warpValue 367 4 0) = sel (.app2 fnanU fb fb) (lv 366 0) (lv 364 0) from rfl,
    sel_ev, app2_ev, fb, lv, pl, var_ev]
  rw [hv (.warpValue 366 4 0) (by decide)]
  simp only [show expT j.val (.warpValue 366 4 0) =
      sel (.app2 fnum fa fa) fib (sel (.app2 ilt fib fia) fib (lv 364 0)) from rfl,
    sel_ev, app2_ev, fa, fia, fib, lv, pl, var_ev]
  rw [hv (.warpValue 364 4 0) (by decide)]
  simp only [show expT j.val (.warpValue 364 4 0) = sel (.app2 fgt fb fa) fib (lv 363 0) from rfl,
    sel_ev, app2_ev, fa, fb, fib, lv, pl, var_ev]
  rw [hv (.warpValue 363 4 0) (by decide)]
  simp only [show expT j.val (.warpValue 363 4 0) = fin1 fa fia fb fib from rfl, fin1,
    sel_ev, app2_ev, fa, fia, fb, fib, lv, pl, var_ev]
  rw [hU.1, hU.2, eb, eib, ap2_congr (K.envR2 L M₀ c j) e0 M₀ (f := fnanU) rfl,
    ap2_congr (K.envR2 L M₀ c j) e0 M₀ (f := fnum) rfl, ap2_congr (K.envR2 L M₀ c j) e0 M₀ (f := fgt) rfl,
    ap2_congr (K.envR2 L M₀ c j) e0 M₀ (f := feq) rfl, ap2_congr (K.envR2 L M₀ c j) e0 M₀ (f := ilt) rfl]
  rfl

/-! ## The last merge is the plain merge's index -/

/-- A predicate's value: 1 or 0. -/
def bv (p : Bool) : Option (Val 𝕜) := some (.int (if p then 1 else 0))

/-- The compiler's last merge picks the plain merge's index (`mB`, code site B) whenever the five
comparisons give predicate values. -/
theorem mF_eq (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) (pn pm pg pe pl : Bool)
    (hn : ap2 e M₀ fnanU t.1 t.1 = bv pn) (hm : ap2 e M₀ fnum s.1 s.1 = bv pm)
    (hg : ap2 e M₀ fgt t.1 s.1 = bv pg) (he : ap2 e M₀ feq t.1 s.1 = bv pe)
    (hl : ap2 e M₀ ilt t.2 s.2 = bv pl) :
    mF e M₀ s t = (mB e M₀ s t).2 := by
  cases pn <;> cases pm <;> cases pg <;> cases pe <;> cases pl <;>
    simp only [mF, mB, condBV, hn, hm, hg, he, hl, bv] <;> rfl

set_option maxHeartbeats 0 in
theorem argmax128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 8 * r) = some ⟨.w64, v⟩ ∧
        ∀ u, (team M₀ r hr).bind (Fn1.evalVal M₀ cvtF) = some u → Val.Agree .w64 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 16 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := argmax128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  obtain ⟨-, -, -, -, -, -, -, hwa⟩ := xchg_ok
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq hwa]
  show (K.envR2 L M₀ (c0 hF) _ (.warpValue 367 4 0)).bind (Fn1.evalVal M₀ cvtF) = some u
  rw [F_eval hF M₀ (c0 hF)]; exact hu

end Sol.AG

#print axioms Sol.AG.argmax128_f32_tree
#print axioms Sol.AG.mF_eq
