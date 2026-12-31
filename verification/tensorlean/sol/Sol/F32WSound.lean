import Sol.F32WEval
import Sol.F32Sound
import Sol.F32Theorem
import Sol.GridCore

/-! # Per-thread soundness for the fp32 `where` kernel, symbolic shapes

The three-input proof (`F32TSound.lean`) with a one-byte condition in place of the first fp32 input.
A thread's shape `S : ShW` gives the two-input shape `S.xy` of its two fp32 inputs, so the two-input
address lemmas apply (`F32WEvalGen.lean`); the condition's addresses are `F32WEval.lean`'s. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32W
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B cell32 lo64 hi64)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- A thread's shape: the condition `c` (one byte per element, row stride `sc` bytes), the two fp32
inputs `x` and `y` (row strides `sx`, `sy` elements), the output `o`. -/
structure ShW where
  cx : ℤ
  tid : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  o : ℤ
  n : ℤ
  W : ℤ
  T : ℤ
  sc : ℤ
  sx : ℤ
  sy : ℤ
  so : ℤ

/-- The two-input shape with inputs `x` and `y`. -/
def ShW.xy (S : ShW) : Sh := ⟨S.cx, S.tid, S.x, S.y, S.o, S.n, S.W, S.T, S.sx, S.sy, S.so⟩

/-- The start of the condition's row. -/
def ShW.Cr (S : ShW) : ℤ := S.c + S.xy.q * S.sc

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

def shapeW (c x y o n W T sc sx sy so : ℤ) (cx i : ℕ) : ShW := ⟨cx, i, c, x, y, o, n, W, T, sc, sx, sy, so⟩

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
  have := qle hL.W1 hL.T0 hL.sc0; have := qle hL.W1 hL.T0 hL.sx0; have := qle hL.W1 hL.T0 hL.sy0
  have := qle hL.W1 hL.T0 hL.so0
  obtain ⟨⟩ := hL
  params_loaded

theorem facts (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (cc.val : ℤ) + i.val < T) :
    Facts cc.val i.val ((256 * (cc.val : ℤ) + i.val) / W) ((256 * (cc.val : ℤ) + i.val) % W) (T / W) c x y o n W T sc sx sy so := by
  have h1 := hL.loaded.t_lt cc i
  have ht0 : 0 ≤ 256 * (cc.val : ℤ) + i.val := by omega
  exact ⟨.of (by omega) (by omega) (by omega) h1 ht hL.T1 hL.W1 hL.W2 hL.n0 hL.n1,
    .of hL.W1 ht0 ht hL.o0 hL.so0 hL.so1 hL.qo hL.oEnd hL.o16 hL.so4 rfl,
    .of hL.W1 ht0 ht hL.c0 hL.sc0 hL.sc1 hL.qc (by linear_combination hL.cEnd) (by have := hL.c16; omega) hL.sc4 rfl,
    .of hL.W1 ht0 ht hL.x0 hL.sx0 hL.sx1 hL.qx hL.xEnd hL.x16 hL.sx4 rfl,
    .of hL.W1 ht0 ht hL.y0 hL.sy0 hL.sy1 hL.qy hL.yEnd hL.y16 hL.sy4 rfl⟩

/-- A thread that has a window does what `kernel` records. -/
theorem ok (hL : F32WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜) (cc : Fin L.nctaid.size)
    (i : Fin 256) (ht : 256 * (cc.val : ℤ) + i.val < T)
    (hc : ∀ j : ℕ, 4 * ((256 * (cc.val : ℤ) + i.val) % W) + j < n →
      ∃ z, M₀.load (c + (256 * (cc.val : ℤ) + i.val) / W * sc + 4 * ((256 * (cc.val : ℤ) + i.val) % W) + j).toNat .w8 = some (.int z)) :
    (kernel).Ok ((params c x y o n W T p44 sc sx sy so).env cc.val i.val) (gridEnvV L 256 cc i) M₀
      (o + 4 * ((256 * (cc.val : ℤ) + i.val) / W * so)) ((256 * (cc.val : ℤ) + i.val) % W) n o
      (o + 4 * (T / W * so) + 16 * W) 16 := by
  have h := facts hL cc i ht
  have henv := hL.loaded.env cc i
  have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
  have sepC := hL.sepC; have sepX := hL.sepX; have sepY := hL.sepY
  generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
  generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
  split_ok 4 henv h
  intro j hj hjn
  replace hj : j < 4 := hj
  obtain ⟨z, hz⟩ := hc j hjn
  interval_cases j <;> exact gTerm_bool (dec_of_val henv (by value h) (by push_cast; ring)) (by omega) hz

end
end Sol.F32W
