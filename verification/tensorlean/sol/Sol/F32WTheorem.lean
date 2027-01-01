import Sol.F32WPaths
import Sol.GridCore
import Sol.F32Theorem
import Sol.ValueCongr

/-!
# The fp32 `where` kernel is correct for every shape meeting the launch preconditions

`where_f32_every_element`: the three-input theorems (`F32TTheorem.lean`) for
the kernel whose first input is a bool condition (one byte per element). A full window stores, for
element `4 r + j`, the choice between its two fp32 inputs by byte `j` of the condition's 32-bit word
(`utV`); a tail window stores the choice by the condition's byte read alone (`utT`). The tail's choice is
a branch on that byte, so its guard must have a value: every byte of the condition's rows that a kernel
reads is an integer (`hcond`), as a bool tensor's bytes are.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32W
open IntEval
open Sol.F32 (cell32 lo64 hi64 env0 elem64)

section
variable {cx tid q r Q c x y o n W T p44 sc sx sy so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q c x y o n W T sc sx sy so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk c 1 q Q sc (16 * W) 4 ∧
    RowOk x 4 q Q sx (16 * W) 16 ∧ RowOk y 4 q Q sy (16 * W) 16

node_values (h : Facts cx tid q r Q c x y o n W T sc sx sy so) in (params c x y o n W T p44 sc sx sy so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. The condition `c` has one byte
per element and row stride `sc` in bytes; the inputs `x` and `y` and the output `o` have fp32 elements
and row strides `sx`, `sy`, `so` in elements. -/
structure F32WLaunch (L : Launch 𝕜) (G : ℕ) (c x y o n W T p44 sc sx sy so : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pc : MemRead.load L.param 0 .w64 = some (.int c)
  px : MemRead.load L.param 8 .w64 = some (.int x)
  py : MemRead.load L.param 16 .w64 = some (.int y)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p6 : MemRead.load L.param 44 .w32 = some (.int p44)
  psc : MemRead.load L.param 48 .w32 = some (.int sc)
  psx : MemRead.load L.param 52 .w32 = some (.int sx)
  psy : MemRead.load L.param 56 .w32 = some (.int sy)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p440 : 0 ≤ p44
  p441 : p44 < 2 ^ 32
  sc0 : 0 ≤ sc
  sx0 : 0 ≤ sx
  sy0 : 0 ≤ sy
  so0 : 0 ≤ so
  sc1 : sc < 2 ^ 31
  sx1 : sx < 2 ^ 31
  sy1 : sy < 2 ^ 31
  so1 : so < 2 ^ 31
  sc4 : sc % 4 = 0
  sx4 : sx % 4 = 0
  sy4 : sy % 4 = 0
  so4 : so % 4 = 0
  c0 : 0 ≤ c
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  o0 : 0 ≤ o
  c16 : c % 16 = 0
  x16 : x % 16 = 0
  y16 : y % 16 = 0
  o16 : o % 16 = 0
  qc : (T / W) * sc < 2 ^ 31
  qx : (T / W) * sx < 2 ^ 31
  qy : (T / W) * sy < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  cEnd : c + (T / W) * sc + 16 * W + 64 < 2 ^ 62
  xEnd : x + 4 * ((T / W) * sx) + 16 * W + 64 < 2 ^ 62
  yEnd : y + 4 * ((T / W) * sy) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepC : c + (T / W) * sc + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ c
  sepX : x + 4 * ((T / W) * sx) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x
  sepY : y + 4 * ((T / W) * sy) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ y

def cell8 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w8) x

/-- The tail's leftover guards: each is the negated comparison with 0 of a condition byte at `A`. -/
def gTerm (A : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (cell8 A)) (.const 0))

/-- A leftover guard has a truth value where its condition byte is an integer. -/
theorem gTerm_bool {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {A : SymTerm} {p z : ℤ}
    (hA : A.evalVal env M = some (.int p)) (hp : 0 ≤ p) (hM : M.load p.toNat .w8 = some (.int z)) :
    ∃ b : Bool, (gTerm A).evalVal env M = some (.int (if b then 1 else 0)) := by
  simp only [gTerm, cell8, SymTerm.evalVal, hA, Option.bind_eq_bind, Option.bind_some]
  simp [Fn1.evalVal, hp, hM, Fn1.isData, Fn1.eval, Fn2.evalVal, Fn2.isData, Fn2.eval, Cmp.eval]
  by_cases hd : (2 : ℤ) ^ Width.w16.bits ∣ z % 2 ^ Width.w8.bits
  · left; simp [hd]
  · right; exact hd

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

theorem F32WLaunch.loaded (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) : (params c x y o n W T p44 sc sx sy so).Loaded L G := by
  launch_loaded hL

theorem facts (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (cc.val : ℤ) + i.val < T) :
    Facts cc.val i.val ((256 * (cc.val : ℤ) + i.val) / W) ((256 * (cc.val : ℤ) + i.val) % W) (T / W) c x y o n W T sc sx sy so := by
  launch_facts hL cc i ht

/-- The launch fits the windows that `kernel` records, if every condition byte of the rows is an integer: the tail tests them. -/
theorem fits (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hcond : ∀ q k : ℕ, q * W < T → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z)) :
    kernel.Fits (params c x y o n W T p44 sc sx sy so) L G M₀ o n W T so 4 16 := by
  launch_fits_threads hL
  intro cc i ht
  have h := facts hL cc i ht
  have henv := hL.loaded.env cc i
  have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
  have hq : (256 * (cc.val : ℤ) + i.val) / W * W < T := lt_of_le_of_lt (Int.ediv_mul_le _ (by omega)) ht
  have sepC := hL.sepC; have sepX := hL.sepX; have sepY := hL.sepY
  generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
  generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
  split_ok 4 henv h
  intro j hj hjn
  replace hj : j < 4 := hj
  replace hjn : 4 * r + (j : ℤ) < n := hjn
  lift q to ℕ using by omega
  lift r to ℕ using by omega
  obtain ⟨z, hz⟩ := hcond q (4 * r + j) hq (by push_cast; omega)
  interval_cases j <;> exact gTerm_bool (dec_of_val henv (by value h) (by push_cast; ring)) (by omega) hz

end

/-- The 32-to-16-bit truncation the kernel applies to a byte permute's result (`cvt.u16.u32`). -/
abbrev trunc16 : Fn1 := Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
  (CTy.int false Width.w16) (CTy.int false Width.w32) Width.w16 Width.w32

/-- A full window's stored value: byte `sel - 0x7770` of the condition word `cw` (a byte permute by
selector `sel`, truncated to 16 bits) is compared with 0; where it is 0 the value is `yv`, else `xv`. -/
def utV (sel : ℤ) (cw xv yv : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 trunc16 (.app3 .prmt cw (.const 0) (.const sel))) (.const 0))
    yv xv

/-- A tail window's stored value: the condition's byte `cb`, zero-extended to 16 bits, is compared with
0; where it is not 0 the value is `xv`, else `yv`. -/
def utT (cb xv yv : SymTerm) : SymTerm :=
  .app3 .selp (.app1 .pnot (.app2 (.setp .eq ⟨.b, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) cb) (.const 0)))
    xv yv

section

variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

/-- The spec for an output element in a full window: byte `sel - 0x7770` of the 32-bit condition word at
`C` chooses between the fp32 input elements at `X` and `Y`, read as halves of the 64-bit words that
hold them. -/
def vecSpec (sel C X Y : ℤ) : SymTerm := utV sel (cell32 (.const C)) (elem64 X) (elem64 Y)

/-- The spec for an output element in a tail window: the condition byte at `Cb` chooses between the
32-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell32 (.const X)) (cell32 (.const Y))

variable (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished)
include hL hdisj hle8 hfit hrun hfin

/-- Every byte at least 8 bytes away from the output rows is unchanged, if every condition byte is an integer. -/
theorem unchanged (hcond : ∀ q k : ℕ, q * W < T → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (z : ℕ) (hz : (z : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ z) : g_f.global.rd z = M₀.rd z :=
  (Split.cells check (fits hL M₀ hcond) hdisj hle8 hfit regs hrun hfin).2.2 z hz

/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working threads and
enough CTAs (`R W ≤ 256 G`), and every condition byte `c + q sc + k` (`q < R`, `k < n`) an integer, element
`k` of row `q` ends in the 32-bit output cell `o + 4 q so + 4 k`, equal to the spec on the condition and
the two input elements at the same row and element: in a full window, byte `k mod 4` of the condition's
32-bit word at `c + q sc + 4 (k / 4)` chooses between halves of 64-bit words; in the tail window, the
condition's byte at `c + q sc + k` chooses between 32-bit cells. -/
theorem where_f32_every_element (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + ((k % 4 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 4 * ((q : ℤ) * sx) + 4 * (k : ℤ)) (y + 4 * ((q : ℤ) * sy) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 4 * ((q : ℤ) * sx) + 4 * (k : ℤ)) (y + 4 * ((q : ℤ) * sy) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  have hcond' (q k : ℕ) (h : q * W < T) := hcond q k (by exact_mod_cast lt_of_mul_lt_mul_right (hT ▸ h) (by have := hL.W1; omega))
  every_element 4 1 from check (fits hL M₀ hcond') [vecSpec, tailSpec, utV, F32.elem64, utT] []

end

end Sol.F32W
#print axioms Sol.F32W.where_f32_every_element
