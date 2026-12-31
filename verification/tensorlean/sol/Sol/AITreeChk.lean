import Sol.AIFinal
import Sol.FoldC3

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
code sites, as in `Sol.MXTreeChk`. The last merge keeps only the index, and the compiler wrote it as
a chain of index selects (`fin1` .. `fin4`, `mF`).

The proof checks (kernel-decided) that every named value of the run (`Sol.letRep`) is the merge of
the right states at all 256 lanes, and composes the steps.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.AI
open Sol.Red128.Kernel (bflySrc findOwn findPull findOwn_mem findPull_mem lt256 ceT_sound2 envR2)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## The merge, as terms -/

def fnanU : Fn2 := .fsetp .nan true .f32 false
def fnum : Fn2 := .fsetp .num false .f32 false
def flt : Fn2 := .fsetp .lt false .f32 false
def feq : Fn2 := .fsetp .eq false .f32 false
def ilt : Fn2 := .setp .lt ⟨.s, .w32⟩
def por (p q : SymTerm) : SymTerm := .app2 (.pbin .or) p q
def pand (p q : SymTerm) : SymTerm := .app2 (.pbin .and) p q
def sel (c a b : SymTerm) : SymTerm := .app3 .selp c a b

/-- +inf as fp32 bits, and the largest int32. -/
def posInf : ℤ := 2139095040
def intMax : ℤ := 2147483647

/-- Whether to take `(b, ib)` over `(a, ia)`, in the operand orders of the four code sites. -/
def cond0 (x : SymTerm) : SymTerm :=
  por (.app2 fnanU x x) (por (.app2 flt x (.const posInf)) (.app2 feq x (.const posInf)))
def condL (a ia x c : SymTerm) : SymTerm :=
  por (pand (por (.app2 fnum a a) (.app2 ilt c ia)) (.app2 fnanU x x))
    (por (.app2 flt x a) (pand (.app2 ilt c ia) (.app2 feq x a)))
def condA (a ia b ib : SymTerm) : SymTerm :=
  por (pand (.app2 fnanU b b) (por (.app2 ilt ib ia) (.app2 fnum a a)))
    (por (.app2 flt b a) (pand (.app2 ilt ib ia) (.app2 feq b a)))
def condB (a ia b ib : SymTerm) : SymTerm :=
  por (pand (.app2 fnanU b b) (por (.app2 fnum a a) (.app2 ilt ib ia)))
    (por (.app2 flt b a) (pand (.app2 feq b a) (.app2 ilt ib ia)))

/-- The named value of site `s` (iteration `m`), a shuffle's incoming value, a shared load. -/
def lv (s m : Nat) : SymTerm := .var (.warpValue s 4 m)
def pl (s : Nat) : SymTerm := .var (.warpValue s 0 0)
def ldv (s : Nat) : SymTerm := .var (.warpValue s 2 0)

/-- Element `c` of row `r` of `x` (row-major fp32 at byte 4096, rows of 1024): half `c % 2` of the
64-bit cell at `4096 + 4096 r + 8 (c / 2)`. -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64)
    (.app1 (.initCell .w64) (.const ((4096 + 4096 * r + 8 * (c / 2) : Nat) : ℤ)))

/-- The value and index sites of slot `k`. -/
def vsite (k : Nat) : Nat := [153, 172, 190, 209].getD k 0
def isite (k : Nat) : Nat := [154, 173, 191, 210].getD k 0

/-- Slot `k`'s value (or index, `isIdx`) after iteration `m` at lane `j`. -/
def slotT (j k m : Nat) (isIdx : Bool) : SymTerm :=
  let r := j / 128
  let l := j % 128
  let c0 := 4 * l + k
  let c1 := 512 + 4 * l + k
  if m = 0 then
    if isIdx then sel (cond0 (xel r c0)) (.const c0) (.const intMax)
    else sel (cond0 (xel r c0)) (xel r c0) (.const posInf)
  else
    let p := condL (lv (vsite k) 0) (lv (isite k) 0) (xel r c1) (.const c1)
    if isIdx then sel p (.const c1) (lv (isite k) 0) else sel p (xel r c1) (lv (vsite k) 0)

/-- The merge of slot `k₂` into slot `k₁` (code site A). -/
def mrgAT (k₁ k₂ : Nat) (isIdx : Bool) : SymTerm :=
  let p := condA (lv (vsite k₁) 1) (lv (isite k₁) 1) (lv (vsite k₂) 1) (lv (isite k₂) 1)
  if isIdx then sel p (lv (isite k₂) 1) (lv (isite k₁) 1) else sel p (lv (vsite k₂) 1) (lv (vsite k₁) 1)

/-- The merge of `(b, ib)` into `(a, ia)` (code site B). -/
def mrgBT (a ia b ib : SymTerm) (isIdx : Bool) : SymTerm :=
  if isIdx then sel (condB a ia b ib) ib ia else sel (condB a ia b ib) b a

/-- The compiler's form of the last merge's index (code site F): with `(a, ia)` the lane's state and
`(b, ib)` the partner's, the index is `ib` when `b > a`, or `b = a` and `ib < ia`, or `b` is NaN and
`a` is a number or `ib < ia`; else `ia`. -/
def fin1 (a ia b ib : SymTerm) : SymTerm := sel (.app2 feq b a) (sel (.app2 ilt ib ia) ib ia) ia
def fin2 (a ia b ib : SymTerm) : SymTerm := sel (.app2 flt b a) ib (fin1 a ia b ib)
def fin3 (a ia b ib : SymTerm) : SymTerm :=
  sel (.app2 fnum a a) ib (sel (.app2 ilt ib ia) ib (fin2 a ia b ib))
def fin4 (a ia b ib : SymTerm) : SymTerm := sel (.app2 fnanU b b) (fin3 a ia b ib) (fin2 a ia b ib)

/-- The last merge's operands. -/
def fa : SymTerm := lv 353 0
def fia : SymTerm := lv 354 0
def fb : SymTerm := pl 355
def fib : SymTerm := pl 356

/-- What lane `j`'s named value `v` must be. -/
def expT (j : Nat) : Var → SymTerm
  | .warpValue s 4 m =>
    if s = 153 then slotT j 0 m false else if s = 154 then slotT j 0 m true
    else if s = 172 then slotT j 1 m false else if s = 173 then slotT j 1 m true
    else if s = 190 then slotT j 2 m false else if s = 191 then slotT j 2 m true
    else if s = 209 then slotT j 3 m false else if s = 210 then slotT j 3 m true
    else if s = 229 then mrgAT 0 2 false else if s = 230 then mrgAT 0 2 true
    else if s = 241 then mrgAT 1 3 false else if s = 242 then mrgAT 1 3 true
    else if s = 253 then mrgBT (lv 229 0) (lv 230 0) (lv 241 0) (lv 242 0) false
    else if s = 254 then mrgBT (lv 229 0) (lv 230 0) (lv 241 0) (lv 242 0) true
    else if s = 353 then mrgBT (ldv 339) (ldv 340) (pl 341) (pl 342) false
    else if s = 354 then mrgBT (ldv 339) (ldv 340) (pl 341) (pl 342) true
    else if s = 363 then fin1 fa fia fb fib
    else if s = 364 then sel (.app2 flt fb fa) fib (lv 363 0)
    else if s = 366 then sel (.app2 fnum fa fa) fib (sel (.app2 ilt fib fia) fib (lv 364 0))
    else if s = 367 then sel (.app2 fnanU fb fb) (lv 366 0) (lv 364 0)
    else
      -- butterfly `t`: results at `267 + 14 t` (value) and `268 + 14 t` (index)
      let a := 253 + 14 * ((s - 267) / 14)
      mrgBT (lv a 0) (lv (a + 1) 0) (pl (a + 2)) (pl (a + 3)) (s % 14 != 1)
  | _ => .const 0

/-- The named values the spec uses. -/
def specVars : List Var :=
  ([153, 154, 172, 173, 190, 191, 209, 210].flatMap fun s => [Var.warpValue s 4 0, .warpValue s 4 1]) ++
  ([229, 230, 241, 242, 253, 254, 267, 268, 281, 282, 295, 296, 309, 310, 323, 324, 353, 354, 363, 364,
    366, 367].map fun s => Var.warpValue s 4 0)

/-- Lane `j`'s named value `v`: a step every lane runs, whose term folds to `X` at lane `j`. -/
def ownHas (j : Nat) (v : Var) (X : SymTerm) : Bool :=
  match findOwn v K.stgs with
  | some (act, T) => act j && Sol.AddConc.teq (foldC3 (K.ceT j) T) X
  | none => false

set_option maxHeartbeats 0 in
theorem lets_ok : (List.range 256).all (fun j => specVars.all fun v => ownHas j v (expT j v)) = true := by
  decide +kernel

/-- Shuffle site `x`: its own value is `T` at every lane, and lane `t` pulls it from lane `sf t`. -/
def pairHas (x : Nat) (T : SymTerm) (sf : Nat → Nat) : Bool :=
  match findOwn (.warpValue x 1 0) K.stgs, findPull (.warpValue x 0 0) K.stgs with
  | some (_, T₁), some (src, T₂) => Sol.AddConc.teq T₁ T && Sol.AddConc.teq T₂ T &&
      (List.range 256).all fun t => src t == sf t
  | _, _ => false

/-- The warp lane whose state lane `t` loads: lane 0 of warp `4 (t / 128) + t % 4`. -/
def ldSrc (t : Nat) : Nat := 32 * (4 * (t / 128) + t % 4)

/-- Shared load site `x` pulls `V` from lane `ldSrc t`. -/
def ldHas (x : Nat) (V : SymTerm) : Bool :=
  match findPull (.warpValue x 2 0) K.stgs with
  | some (src, V₁) => Sol.AddConc.teq V₁ V && (List.range 256).all fun t => src t == ldSrc t
  | none => false

/-- The int32-to-int64 conversion of the index output. -/
def cvtF : Fn1 := .cvtData none {} (.int true .w64) (.int true .w32) .w64 .w32

set_option maxHeartbeats 0 in
theorem xchg_ok : ((List.range 5).all fun t =>
      pairHas (255 + 14 * t) (lv (253 + 14 * t) 0) (bflySrc (2 ^ t)) &&
      pairHas (256 + 14 * t) (lv (254 + 14 * t) 0) (bflySrc (2 ^ t))) = true ∧
    ldHas 339 (lv 323 0) = true ∧ ldHas 340 (lv 324 0) = true ∧
    pairHas 341 (ldv 339) (bflySrc 1) = true ∧ pairHas 342 (ldv 340) (bflySrc 1) = true ∧
    pairHas 355 (lv 353 0) (bflySrc 2) = true ∧ pairHas 356 (lv 354 0) (bflySrc 2) = true ∧
    Sol.AddConc.teq (K.out 0).val (.app1 cvtF (lv 367 0)) = true := by
  decide +kernel

end Sol.AI
