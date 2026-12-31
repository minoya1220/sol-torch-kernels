import Sol.AIFinal
import Sol.Red128Arg

/-!
# The 128-lane row argmin: the output as the kernel's merge tree over the row

`Sol.AI.argmin128_f32_tree`: in any finished run on the fixed launch, for each row `r < 2`, output
cell `65536 + 8 r` holds the index (converted from int32 to int64) that the kernel's merge tree picks,
where each state is a (value, index) pair and

* lane `l` of team `r` keeps four slots: slot `k` starts from column `4 l + k` against
  (+inf, int32 max) (`m0`), then takes column `512 + 4 l + k` (`mL`);
* the lane merges slot 2 into slot 0 and slot 3 into slot 1 (`mA`), then those two (`mB`);
* the warp merges each lane's state with lane `j xor 2^s`'s for `s = 0 .. 4` (`mB`, own state
  first);
* lane 0 of each warp stores its warp's state in shared memory; after the barrier lane `j` loads
  warp `4 (j / 128) + j % 4`'s state, merges with lane `j xor 1`'s (`mB`) and takes the index of the
  merge with lane `j xor 2`'s (`mF`).

Each merge takes the second state when its value is NaN and the first's is not or has a larger
index, or its value is smaller, or the values are equal and its index is smaller: the comparisons
are the kernel's (`setp.nan`, `setp.num`, `setp.lt`, `setp.eq` on fp32, `setp.lt.s32` on the
indices, `selp`). `m0`, `mL`, `mA` and `mB` are that merge in the operand orders of the kernel's
code sites. The last merge keeps only the index, and the compiler wrote it as a chain of index selects (`mF`).
`mF_eq` shows that `mF` picks `mB`'s index whenever the comparisons give predicate values.

The proof checks (kernel-decided) that every named value of the run (`Sol.letRep`) is the merge of
the right states at all 256 lanes, and composes the steps.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2

namespace Sol.AI
open Sol.Red128.Kernel (bflySrc ldSrc xel)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def fnanU : Fn2 := .fsetp .nan true .f32 false
def fnum : Fn2 := .fsetp .num false .f32 false
def flt : Fn2 := .fsetp .lt false .f32 false
def feq : Fn2 := .fsetp .eq false .f32 false
def ilt : Fn2 := .setp .lt ⟨.s, .w32⟩

/-- +inf as fp32 bits, and the largest int32. -/
def posInf : ℤ := 2139095040
def intMax : ℤ := 2147483647

/-- The int32-to-int64 conversion of the index output. -/
def cvtF : Fn1 := .cvtData none {} (.int true .w64) (.int true .w32) .w64 .w32

/-! ## The merges on values -/

/-- A two-operand function of two values, operands evaluated first to last. -/
def ap2 (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (f : Fn2) (A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  let u ← A; let w ← B; f.evalVal e M₀ u w

/-- `selp`: `A` where the condition is 1, else `B`. -/
def selV (C A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  if (← C) = .int 1 then A else B

def cond0V (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ fnanU x x)
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ flt x (some (.int posInf))) (ap2 e M₀ feq x (some (.int posInf))))

def condLV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia x c : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt c ia))
      (ap2 e M₀ fnanU x x))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ flt x a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt c ia) (ap2 e M₀ feq x a)))

def condAV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ ilt ib ia) (ap2 e M₀ fnum a a)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ flt b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt ib ia) (ap2 e M₀ feq b a)))

def condBV (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt ib ia)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ flt b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ feq b a) (ap2 e M₀ ilt ib ia)))

/-- A (value, index) state. -/
abbrev St (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] := Option (Val 𝕜) × Option (Val 𝕜)

/-- The first step: column `c`'s value `x` against (+inf, int32 max). -/
def m0 (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : Option (Val 𝕜)) (c : ℤ) : St 𝕜 :=
  (selV (cond0V e M₀ x) x (some (.int posInf)), selV (cond0V e M₀ x) (some (.int c)) (some (.int intMax)))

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
  let f2 := selV (ap2 e M₀ flt t.1 s.1) t.2 f1
  selV (ap2 e M₀ fnanU t.1 t.1) (selV (ap2 e M₀ fnum s.1 s.1) t.2 (selV (ap2 e M₀ ilt t.2 s.2) t.2 f2)) f2

/-- Team `r`'s final index (lane `128 r`'s): the last merge of `uv 1` with lane `128 r + 2`'s. -/
def team (M₀ : Mem 𝕜) (r : Nat) (hr : r < 2) : Option (Val 𝕜) :=
  let j : Fin E.ntid := ⟨128 * r, by show _ < 256; omega⟩
  mF e0 M₀ (uv M₀ 1 j) (uv M₀ 1 (srcFin (bflySrc 2) j))

/-! ## The kernel's values are the spec's -/

/-- The merges above and their sites, for the shared proof (`Sol.Red128Arg`). -/
def A : Red128.Arg :=
  { cmp := flt, start := posInf, slot := fun k => [153, 172, 190, 209].getD k 0, mrg := 229, lane := 253, ld := 339 }

theorem tv_eq (M₀ : Mem 𝕜) : ∀ s j, tv M₀ s j = A.tv M₀ s j
  | 0, _ => rfl
  | s + 1, j => by simp only [tv, Red128.Arg.tv, tv_eq]; rfl

theorem uv_eq (M₀ : Mem 𝕜) : ∀ s j, uv M₀ s j = A.uv M₀ s j
  | 0, _ => tv_eq M₀ 5 _
  | s + 1, j => by simp only [uv, Red128.Arg.uv, uv_eq]; rfl

set_option maxHeartbeats 0 in
theorem lets_ok : K.argLets A = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem shape_ok : K.argXchg A = true ∧ K.argLastIdx A = true ∧
    Sol.AddConc.teq (K.out 0).val (.app1 cvtF (Red128.Arg.lv 367 0)) = true := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs Sol.Red128.Kernel.out

theorem mF_arg (M₀ : Mem 𝕜) (s t : St 𝕜) : mF e0 M₀ s t = A.mF e0 M₀ s t := rfl

/-- The kernel's last named value on lane `128 r` is `team r`. -/
theorem team_ev {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (r : Nat) (hr : r < 2) :
    K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩ (.warpValue 367 4 0) = team M₀ r hr := by
  simp only [team, mF_arg, uv_eq]
  exact Red128.Kernel.idx_ev ok hF.toK M₀ (c0 hF) lets_ok shape_ok.1 shape_ok.2.1 _

/-! ## The last merge is the plain merge's index -/

/-- A predicate's value: 1 or 0. -/
def bv (p : Bool) : Option (Val 𝕜) := some (.int (if p then 1 else 0))

/-- The compiler's last merge picks the plain merge's index (`mB`, code site B) whenever the five
comparisons give predicate values. -/
theorem mF_eq (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s t : St 𝕜) (pn pm pg pe pl : Bool)
    (hn : ap2 e M₀ fnanU t.1 t.1 = bv pn) (hm : ap2 e M₀ fnum s.1 s.1 = bv pm)
    (hg : ap2 e M₀ flt t.1 s.1 = bv pg) (he : ap2 e M₀ feq t.1 s.1 = bv pe)
    (hl : ap2 e M₀ ilt t.2 s.2 = bv pl) :
    mF e M₀ s t = (mB e M₀ s t).2 := by
  cases pn <;> cases pm <;> cases pg <;> cases pe <;> cases pl <;>
    simp only [mF, mB, condBV, hn, hm, hg, he, hl, bv] <;> rfl

theorem argmin128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2), ∃ v, g_f.global.rd (outBase + 8 * r) = some ⟨.w64, v⟩ ∧
        ∀ u, (team M₀ r hr).bind (Fn1.evalVal M₀ cvtF) = some u → Val.Agree .w64 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 16 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := argmin128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  refine ⟨v, hrd, fun u hu => hag u ?_⟩
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2]
  exact (congrArg (·.bind (Fn1.evalVal M₀ cvtF)) (team_ev hF M₀ r hr)).trans hu

end Sol.AI

#print axioms Sol.AI.argmin128_f32_tree
#print axioms Sol.AI.mF_eq
