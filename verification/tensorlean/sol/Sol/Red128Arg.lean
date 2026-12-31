import Sol.Red128Tree

/-!
# Merge trees of the reductions that carry an index (`min`, `max`, `argmin`, `argmax`)

A state is a (value, index) pair. The kernel names each merge's two results by variables (`Kernel.lets`), so its
terms stay small. An `Arg` gives what differs between the four kernels: the comparison, the start value and the
sites. `Kernel.argLets` checks that every named value is the merge of the right states on all 256 lanes, and
`Kernel.argXchg` checks the exchanges. `uv1_eval` is what they imply: the states after the barrier and one
butterfly are the merge tree `Arg.uv` over the row.

The merges `m0`, `mL`, `mA`, `mB` and `mF` are the kernel's five code sites, whose operand orders differ.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open Sol.AddConc (teq eq_of_teq)
open PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Red128.Kernel (bflySrc ldSrc xel)

namespace Sol.Red128

/-- What differs between the kernels. -/
structure Arg where
  /-- The comparison that takes the second value over the first (`setp.lt` or `setp.gt`), and the start value. -/
  cmp : Fn2
  start : ℤ
  /-- The value site of slot `k`, of the merge of slots 0 and 2 (that of slots 1 and 3 is 12 on) and of the lane's
  state. Each index site is one on. -/
  slot : Nat → Nat
  mrg : Nat
  lane : Nat
  /-- The load of the value after the barrier. -/
  ld : Nat

namespace Arg

def fnanU : Fn2 := .fsetp .nan true .f32 false
def fnum : Fn2 := .fsetp .num false .f32 false
def feq : Fn2 := .fsetp .eq false .f32 false
def ilt : Fn2 := .setp .lt ⟨.s, .w32⟩
def intMax : ℤ := 2147483647

/-! ## The merges, as terms -/

def por (p q : SymTerm) : SymTerm := .app2 (.pbin .or) p q
def pand (p q : SymTerm) : SymTerm := .app2 (.pbin .and) p q
def sel (c a b : SymTerm) : SymTerm := .app3 .selp c a b

/-- The named value of site `s` (iteration `m`), a shuffle's incoming value, a shared load. -/
def lv (s m : Nat) : SymTerm := .var (.warpValue s 4 m)
def pl (s : Nat) : SymTerm := .var (.warpValue s 0 0)
def ldv (s : Nat) : SymTerm := .var (.warpValue s 2 0)

section
variable (A : Arg)

def cond0 (x : SymTerm) : SymTerm :=
  por (.app2 fnanU x x) (por (.app2 A.cmp x (.const A.start)) (.app2 feq x (.const A.start)))
def condL (a ia x c : SymTerm) : SymTerm :=
  por (pand (por (.app2 fnum a a) (.app2 ilt c ia)) (.app2 fnanU x x))
    (por (.app2 A.cmp x a) (pand (.app2 ilt c ia) (.app2 feq x a)))
def condA (a ia b ib : SymTerm) : SymTerm :=
  por (pand (.app2 fnanU b b) (por (.app2 ilt ib ia) (.app2 fnum a a)))
    (por (.app2 A.cmp b a) (pand (.app2 ilt ib ia) (.app2 feq b a)))
def condB (a ia b ib : SymTerm) : SymTerm :=
  por (pand (.app2 fnanU b b) (por (.app2 fnum a a) (.app2 ilt ib ia)))
    (por (.app2 A.cmp b a) (pand (.app2 feq b a) (.app2 ilt ib ia)))

/-- A state's two terms: `(b, ib)` where the condition holds, else `(a, ia)`. -/
abbrev TS := SymTerm × SymTerm
def pick (c : SymTerm) (t s : TS) : TS := (sel c t.1 s.1, sel c t.2 s.2)

def t0 (x : SymTerm) (c : ℤ) : TS := pick (A.cond0 x) (x, .const c) (.const A.start, .const intMax)
def tL (s : TS) (x : SymTerm) (c : ℤ) : TS := pick (A.condL s.1 s.2 x (.const c)) (x, .const c) s
def tA (s t : TS) : TS := pick (A.condA s.1 s.2 t.1 t.2) t s
def tB (s t : TS) : TS := pick (A.condB s.1 s.2 t.1 t.2) t s

/-- The state named at sites `s` and `s + 1`, received there, or loaded there. -/
def named (s m : Nat) : TS := (lv s m, lv (s + 1) m)
def recv (s : Nat) : TS := (pl s, pl (s + 1))
def loaded (s : Nat) : TS := (ldv s, ldv (s + 1))

end

/-! ## The merges, on values -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A two-operand function of two values, operands evaluated first to last. -/
def ap2 (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (f : Fn2) (A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  let u ← A; let w ← B; f.evalVal e M₀ u w

/-- `selp`: `A` where the condition is 1, else `B`. -/
def selV (C A B : Option (Val 𝕜)) : Option (Val 𝕜) := do
  if (← C) = .int 1 then A else B

/-- A (value, index) state. -/
abbrev St (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] := Option (Val 𝕜) × Option (Val 𝕜)

/-- No valuation: the merges and the inputs read none. -/
def e0 : Var → Option (Val 𝕜) := fun _ => none

/-- The two values of a term state. -/
def ev (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (s : TS) : St 𝕜 := (s.1.evalVal e M₀, s.2.evalVal e M₀)

/-- Column `c` of row `r`. -/
def xv (M₀ : Mem 𝕜) (r c : Nat) : Option (Val 𝕜) := (xel r c).evalVal e0 M₀

section
variable (A : Arg) (e : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)

def cond0V (x : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ fnanU x x)
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ A.cmp x (some (.int A.start))) (ap2 e M₀ feq x (some (.int A.start))))
def condLV (a ia x c : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt c ia))
      (ap2 e M₀ fnanU x x))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ A.cmp x a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt c ia) (ap2 e M₀ feq x a)))
def condAV (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ ilt ib ia) (ap2 e M₀ fnum a a)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ A.cmp b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ ilt ib ia) (ap2 e M₀ feq b a)))
def condBV (a ia b ib : Option (Val 𝕜)) : Option (Val 𝕜) :=
  ap2 e M₀ (.pbin .or) (ap2 e M₀ (.pbin .and) (ap2 e M₀ fnanU b b) (ap2 e M₀ (.pbin .or) (ap2 e M₀ fnum a a) (ap2 e M₀ ilt ib ia)))
    (ap2 e M₀ (.pbin .or) (ap2 e M₀ A.cmp b a) (ap2 e M₀ (.pbin .and) (ap2 e M₀ feq b a) (ap2 e M₀ ilt ib ia)))

def pickV (c : Option (Val 𝕜)) (t s : St 𝕜) : St 𝕜 := (selV c t.1 s.1, selV c t.2 s.2)

def m0 (x : Option (Val 𝕜)) (c : ℤ) : St 𝕜 :=
  pickV (cond0V A e M₀ x) (x, some (.int c)) (some (.int A.start), some (.int intMax))
def mL (s : St 𝕜) (x : Option (Val 𝕜)) (c : ℤ) : St 𝕜 :=
  pickV (condLV A e M₀ s.1 s.2 x (some (.int c))) (x, some (.int c)) s
def mA (s t : St 𝕜) : St 𝕜 := pickV (condAV A e M₀ s.1 s.2 t.1 t.2) t s
def mB (s t : St 𝕜) : St 𝕜 := pickV (condBV A e M₀ s.1 s.2 t.1 t.2) t s

/-- The compiler's last merge in `argmin` and `argmax`, index only: `(b, ib)` into `(a, ia)`. -/
def mF (s t : St 𝕜) : Option (Val 𝕜) :=
  let f1 := selV (ap2 e M₀ feq t.1 s.1) (selV (ap2 e M₀ ilt t.2 s.2) t.2 s.2) s.2
  let f2 := selV (ap2 e M₀ A.cmp t.1 s.1) t.2 f1
  selV (ap2 e M₀ fnanU t.1 t.1) (selV (ap2 e M₀ fnum s.1 s.1) t.2 (selV (ap2 e M₀ ilt t.2 s.2) t.2 f2)) f2

/-- Lane `j`'s state before the butterflies. -/
def laneSt (j : Nat) : St 𝕜 :=
  let s1 (k : Nat) : St 𝕜 :=
    mL A e0 M₀ (m0 A e0 M₀ (xv M₀ (j / 128) (4 * (j % 128) + k)) ((4 * (j % 128) + k : Nat) : ℤ))
      (xv M₀ (j / 128) (512 + 4 * (j % 128) + k)) ((512 + 4 * (j % 128) + k : Nat) : ℤ)
  mB A e0 M₀ (mA A e0 M₀ (s1 0) (s1 2)) (mA A e0 M₀ (s1 1) (s1 3))

/-- The warp tree: stage `s + 1` merges lane `j xor 2^s`'s stage-`s` state into lane `j`'s. -/
def tv {n : Nat} : Nat → Fin n → St 𝕜
  | 0, j => laneSt A M₀ j.val
  | s + 1, j => mB A e0 M₀ (tv s j) (tv s (srcFin (bflySrc (2 ^ s)) j))

/-- After the barrier: the state lane `j` loads, then the butterflies. -/
def uv {n : Nat} : Nat → Fin n → St 𝕜
  | 0, j => tv A M₀ 5 (srcFin ldSrc j)
  | s + 1, j => mB A e0 M₀ (uv s j) (uv s (srcFin (bflySrc (2 ^ s)) j))

/-! ## The merges do not read the valuation -/

variable {A e M₀}

theorem ap2_congr {f : Fn2} (hf : fn2EnvFree f = true) : ap2 e M₀ f = ap2 e0 M₀ f := by
  funext a b; simp only [ap2, fn2_evalVal_congr (e₁ := e) (e₂ := e0) M₀ hf]

theorem congr_e0 (hA : fn2EnvFree A.cmp = true) :
    m0 A e M₀ = m0 A e0 M₀ ∧ mL A e M₀ = mL A e0 M₀ ∧ mA A e M₀ = mA A e0 M₀ ∧ mB A e M₀ = mB A e0 M₀ ∧
    mF A e M₀ = mF A e0 M₀ := by
  have h1 := ap2_congr (e := e) (M₀ := M₀) hA
  have h2 := ap2_congr (e := e) (M₀ := M₀) (f := .pbin .or) rfl
  have h3 := ap2_congr (e := e) (M₀ := M₀) (f := .pbin .and) rfl
  have h4 := ap2_congr (e := e) (M₀ := M₀) (f := fnanU) rfl
  have h5 := ap2_congr (e := e) (M₀ := M₀) (f := fnum) rfl
  have h6 := ap2_congr (e := e) (M₀ := M₀) (f := feq) rfl
  have h7 := ap2_congr (e := e) (M₀ := M₀) (f := ilt) rfl
  refine ⟨funext₂ fun _ _ => ?_, funext₃ fun _ _ _ => ?_, funext₂ fun _ _ => ?_, funext₂ fun _ _ => ?_,
    funext₂ fun _ _ => ?_⟩ <;>
    simp only [m0, mL, mA, mB, mF, cond0V, condLV, condAV, condBV, h1, h2, h3, h4, h5, h6, h7]

omit [IsStrictOrderedRing 𝕜]

/-! A term merge's value is the value merge of its operands' values. -/

theorem ev_t0 (x : SymTerm) (c : ℤ) : ev e M₀ (t0 A x c) = m0 A e M₀ (x.evalVal e M₀) c := rfl
theorem ev_tL (s : TS) (x : SymTerm) (c : ℤ) : ev e M₀ (tL A s x c) = mL A e M₀ (ev e M₀ s) (x.evalVal e M₀) c := rfl
theorem ev_tA (s t : TS) : ev e M₀ (tA A s t) = mA A e M₀ (ev e M₀ s) (ev e M₀ t) := rfl
theorem ev_tB (s t : TS) : ev e M₀ (tB A s t) = mB A e M₀ (ev e M₀ s) (ev e M₀ t) := rfl

theorem xel_ev (r c : Nat) : (xel r c).evalVal e M₀ = xv M₀ r c := by unfold xv xel; split <;> rfl

end
end Arg

/-! ## The kernel's named values and exchanges, checked against the merges -/

namespace Kernel
open Arg
variable (K : Kernel) (A : Arg)

/-- Lane `j`'s named values at sites `s` and `s + 1` are steps every lane runs, whose terms fold to `T`. -/
def isNamed (j s m : Nat) (T : TS) : Bool :=
  let one (v : Var) (X : SymTerm) : Bool := match findOwn v K.stgs with
    | some (act, T) => act j && teq (foldC3 (K.ceT j) T) X
    | none => false
  one (.warpValue s 4 m) T.1 && one (.warpValue (s + 1) 4 m) T.2

/-- The shuffles `x` and `x + 1` send the state `s`, and lane `t` receives it from lane `src t`. -/
def pairs2 (x : Nat) (s : TS) (src : Nat → Nat) : Bool := K.pairs x s.1 src && K.pairs (x + 1) s.2 src

def argLets : Bool := fn2EnvFree A.cmp && (List.range 256).all fun j =>
  let r := j / 128
  let l := j % 128
  ((List.range 4).all fun k =>
    K.isNamed j (A.slot k) 0 (A.t0 (xel r (4 * l + k)) ((4 * l + k : Nat) : ℤ)) &&
    K.isNamed j (A.slot k) 1 (A.tL (named (A.slot k) 0) (xel r (512 + 4 * l + k)) ((512 + 4 * l + k : Nat) : ℤ))) &&
  K.isNamed j A.mrg 0 (A.tA (named (A.slot 0) 1) (named (A.slot 2) 1)) &&
  K.isNamed j (A.mrg + 12) 0 (A.tA (named (A.slot 1) 1) (named (A.slot 3) 1)) &&
  K.isNamed j A.lane 0 (A.tB (named A.mrg 0) (named (A.mrg + 12) 0)) &&
  ((List.range 5).all fun t =>
    K.isNamed j (A.lane + 14 * (t + 1)) 0 (A.tB (named (A.lane + 14 * t) 0) (recv (A.lane + 14 * t + 2)))) &&
  K.isNamed j (A.ld + 14) 0 (A.tB (loaded A.ld) (recv (A.ld + 2)))

def argXchg : Bool :=
  ((List.range 5).all fun t => K.pairs2 (A.lane + 14 * t + 2) (named (A.lane + 14 * t) 0) (bflySrc (2 ^ t))) &&
  K.pulls (.warpValue A.ld 2 0) (lv (A.lane + 14 * 5) 0) ldSrc &&
  K.pulls (.warpValue (A.ld + 1) 2 0) (lv (A.lane + 14 * 5 + 1) 0) ldSrc &&
  K.pairs2 (A.ld + 2) (loaded A.ld) (bflySrc (2 ^ 0)) &&
  K.pairs2 (A.ld + 16) (named (A.ld + 14) 0) (bflySrc (2 ^ 1))

/-- The last merge of `min` and `max`: value and index. -/
def argLast : Bool := (List.range 256).all fun j =>
  K.isNamed j (A.ld + 28) 0 (A.tB (named (A.ld + 14) 0) (recv (A.ld + 16)))

/-- The last merge of `argmin` and `argmax`: with `(a, ia)` the lane's state and `(b, ib)` the partner's, the index
is `ib` when `b` compares over `a`, or `b = a` and `ib < ia`, or `b` is NaN and `a` is a number or `ib < ia`; else
`ia`. The compiler wrote it as a chain of index selects. -/
def argLastIdx : Bool := (List.range 256).all fun j =>
  let a := lv (A.ld + 14) 0
  let ia := lv (A.ld + 15) 0
  let b := pl (A.ld + 16)
  let ib := pl (A.ld + 17)
  K.isNamed j (A.ld + 24) 0 (sel (.app2 feq b a) (sel (.app2 ilt ib ia) ib ia) ia, sel (.app2 A.cmp b a) ib (lv (A.ld + 24) 0)) &&
  K.isNamed j (A.ld + 27) 0 (sel (.app2 fnum a a) ib (sel (.app2 ilt ib ia) ib (lv (A.ld + 25) 0)),
    sel (.app2 fnanU b b) (lv (A.ld + 27) 0) (lv (A.ld + 25) 0))

/-! ## Evaluation -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {K A}

theorem pulls2_ev (hK : K.Ok) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {v v' : Var} {s : TS}
    {src : Nat → Nat} (h : K.pulls v s.1 src = true) (h' : K.pulls v' s.2 src = true) (j : Fin K.E.ntid) :
    ev (K.envR2 L M₀ c j) M₀ (.var v, .var v') = ev (K.envR2 L M₀ c (srcFin src j)) M₀ s :=
  Prod.ext (pulls_eval hK M₀ c h j) (pulls_eval hK M₀ c h' j)

theorem pairs2_ev (hK : K.Ok) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {x : Nat} {s : TS}
    {src : Nat → Nat} (h : K.pairs2 x s src = true) (j : Fin K.E.ntid) :
    ev (K.envR2 L M₀ c j) M₀ (recv x) = ev (K.envR2 L M₀ c (srcFin src j)) M₀ s := by
  simp only [pairs2, pairs, Bool.and_eq_true] at h
  exact pulls2_ev hK M₀ c h.1.2 h.2.2 j

section
variable (hK : K.Ok) {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
include hK hF

theorem named_ev (j : Fin K.E.ntid) {s m : Nat} {T : TS} (h : K.isNamed j.val s m T = true) :
    ev (K.envR2 L M₀ c j) M₀ (named s m) = ev (K.envR2 L M₀ c j) M₀ T := by
  have one : ∀ {v X}, (match findOwn v K.stgs with
      | some (act, T) => act j.val && teq (foldC3 (K.ceT j.val) T) X
      | none => false) = true → K.envR2 L M₀ c j v = X.evalVal (K.envR2 L M₀ c j) M₀ := by
    intro v X h
    split at h
    · rename_i act T hf
      simp only [Bool.and_eq_true] at h
      rw [← eq_of_teq h.2, foldC3_eval (ceT_sound2 hK.steps.1 hK.steps.2.1 hK.steps.2.2.1 hF M₀ c j) T, envR2,
        stgEnvs_own M₀ hK.steps.1 (findOwn_mem hf), ite_eq_left h.1]
    · cases h
  simp only [isNamed, Bool.and_eq_true] at h
  exact Prod.ext (one h.1) (one h.2)

variable (hl : K.argLets A = true)
include hl

theorem lane_ev (j : Fin K.E.ntid) : ev (K.envR2 L M₀ c j) M₀ (named A.lane 0) = laneSt A M₀ j.val := by
  simp only [argLets, Bool.and_eq_true] at hl
  obtain ⟨hA, hl⟩ := hl
  have h := all256 hl j
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs, h02⟩, h13⟩, hB⟩, -⟩, -⟩ := h
  obtain ⟨c0, cL, cA, cB, -⟩ := congr_e0 (e := K.envR2 L M₀ c j) (M₀ := M₀) hA
  have S : ∀ k < 4, ev (K.envR2 L M₀ c j) M₀ (named (A.slot k) 1) =
      mL A e0 M₀ (m0 A e0 M₀ (xv M₀ (j.val / 128) (4 * (j.val % 128) + k)) ((4 * (j.val % 128) + k : Nat) : ℤ))
        (xv M₀ (j.val / 128) (512 + 4 * (j.val % 128) + k)) ((512 + 4 * (j.val % 128) + k : Nat) : ℤ) := by
    intro k hk
    have hk := List.all_eq_true.mp hs k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true] at hk
    rw [named_ev hK hF M₀ c j hk.2, ev_tL, named_ev hK hF M₀ c j hk.1, ev_t0, xel_ev, xel_ev, c0, cL]
  rw [named_ev hK hF M₀ c j hB, ev_tB, named_ev hK hF M₀ c j h02, named_ev hK hF M₀ c j h13, ev_tA, ev_tA, cA, cB,
    S 0 (by decide), S 1 (by decide), S 2 (by decide), S 3 (by decide)]
  rfl

variable (hx : K.argXchg A = true)
include hx

/-- The warp butterflies: stage `t`'s state at lane `j`. -/
theorem tv_ev : ∀ t, t ≤ 5 → ∀ j : Fin K.E.ntid,
    ev (K.envR2 L M₀ c j) M₀ (named (A.lane + 14 * t) 0) = tv A M₀ t j
  | 0, _, j => lane_ev hK hF M₀ c hl j
  | t + 1, ht, j => by
    have ih := tv_ev t (by omega)
    have hl' := hl
    have hx' := hx
    simp only [argLets, argXchg, Bool.and_eq_true] at hl' hx'
    have h := all256 hl'.2 j
    simp only [Bool.and_eq_true] at h
    have hs := pairs2_ev hK M₀ c (List.all_eq_true.mp hx'.1.1.1.1 t (List.mem_range.mpr ht)) j
    rw [named_ev hK hF M₀ c j (List.all_eq_true.mp h.1.2 t (List.mem_range.mpr ht)), ev_tB, hs, ih, ih, (congr_e0 hl'.1).2.2.2.1]
    rfl

/-- After the barrier and one butterfly. -/
theorem uv1_ev (j : Fin K.E.ntid) : ev (K.envR2 L M₀ c j) M₀ (named (A.ld + 14) 0) = uv A M₀ 1 j := by
  have hl' := hl
  have hx' := hx
  simp only [argLets, argXchg, Bool.and_eq_true] at hl' hx'
  have h := all256 hl'.2 j
  simp only [Bool.and_eq_true] at h
  have ld : ∀ j, ev (K.envR2 L M₀ c j) M₀ (loaded A.ld) = uv A M₀ 0 j := fun j =>
    (pulls2_ev hK M₀ c (s := named (A.lane + 14 * 5) 0) hx'.1.1.1.2 hx'.1.1.2 j).trans
      (tv_ev hK hF M₀ c hl hx 5 le_rfl _)
  rw [named_ev hK hF M₀ c j h.2, ev_tB, pairs2_ev hK M₀ c hx'.1.2 j, ld, ld, (congr_e0 hl'.1).2.2.2.1]
  rfl

/-- What lane `j` receives in the last butterfly. -/
theorem last_ev (j : Fin K.E.ntid) :
    ev (K.envR2 L M₀ c j) M₀ (recv (A.ld + 16)) = uv A M₀ 1 (srcFin (bflySrc (2 ^ 1)) j) := by
  have hx' := hx
  simp only [argXchg, Bool.and_eq_true] at hx'
  rw [pairs2_ev hK M₀ c hx'.2 j, uv1_ev hK hF M₀ c hl hx]

theorem uv2_ev (h2 : K.argLast A = true) (j : Fin K.E.ntid) :
    (K.envR2 L M₀ c j (.warpValue (A.ld + 28) 4 0), K.envR2 L M₀ c j (.warpValue (A.ld + 29) 4 0)) = uv A M₀ 2 j := by
  show ev (K.envR2 L M₀ c j) M₀ (named (A.ld + 28) 0) = _
  have hl' := hl
  simp only [argLets, Bool.and_eq_true] at hl'
  rw [named_ev hK hF M₀ c j (all256 h2 j), ev_tB, uv1_ev hK hF M₀ c hl hx, last_ev hK hF M₀ c hl hx, (congr_e0 hl'.1).2.2.2.1]
  rfl

theorem idx_ev (h2 : K.argLastIdx A = true) (j : Fin K.E.ntid) :
    K.envR2 L M₀ c j (.warpValue (A.ld + 28) 4 0) =
      mF A e0 M₀ (uv A M₀ 1 j) (uv A M₀ 1 (srcFin (bflySrc (2 ^ 1)) j)) := by
  have hl' := hl
  simp only [argLets, Bool.and_eq_true] at hl'
  have h := all256 h2 j
  simp only [Bool.and_eq_true] at h
  have e1 := Prod.mk.inj (named_ev hK hF M₀ c j h.1)
  have e2 := Prod.mk.inj (named_ev hK hF M₀ c j h.2)
  rw [← uv1_ev hK hF M₀ c hl hx j, ← last_ev hK hF M₀ c hl hx j, ← (congr_e0 (e := K.envR2 L M₀ c j) hl'.1).2.2.2.2]
  let e := K.envR2 L M₀ c j
  let v (s : Nat) := e (.warpValue (A.ld + s) 4 0)
  let b := e (.warpValue (A.ld + 16) 0 0)
  let ib := e (.warpValue (A.ld + 17) 0 0)
  have e28 : v 28 = selV (ap2 e M₀ fnanU b b) (v 27) (v 25) := e2.2
  have e27 : v 27 = selV (ap2 e M₀ fnum (v 14) (v 14)) ib (selV (ap2 e M₀ ilt ib (v 15)) ib (v 25)) := e2.1
  have e25 : v 25 = selV (ap2 e M₀ A.cmp b (v 14)) ib (v 24) := e1.2
  have e24 : v 24 = selV (ap2 e M₀ feq b (v 14)) (selV (ap2 e M₀ ilt ib (v 15)) ib (v 15)) (v 15) := e1.1
  rw [e24] at e25; rw [e25] at e27 e28; rw [e27] at e28
  exact e28

end
end Kernel
end Sol.Red128
