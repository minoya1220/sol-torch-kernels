import Sol.T16WPaths
import Sol.GridCore
import Sol.T16Theorem
import Sol.F32WTheorem

/-!
# The bf16 and fp16 `where` kernels are correct for every shape meeting the launch preconditions

`where16_every_element`, for either kernel's body (`IsBody`), with the instances
`where_bf16_every_element` and `where_f16_every_element`. The fp32 kernel's proof (`F32WTheorem.lean`)
on the 16-bit three-input kernel's layout (`T16Theorem.lean`). A full window stores four 32-bit cells,
each two 16-bit elements: element `8 r + 2 j + h` (`h < 2`) is the choice between its two inputs by byte
`2 (j mod 2) + h` of the condition's 32-bit word at `Cr + 8 r + 4 (j / 2)` (`vtW`). A tail window stores
16-bit elements, each the choice by the condition's byte read alone (`utT`), whose guard needs the byte
to be an integer (`hcond`), as a bool tensor's bytes are.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16W
open IntEval
open Sol.T16 (env0 cell32 cell16)
open Sol.F32W (trunc16 utV utT cell8)

section
variable {cx tid q r Q c x y o n W T p44 sc sx sy so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q c x y o n W T sc sx sy so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk c 1 q Q sc (16 * W) 8 ∧
    RowOk x 2 q Q sx (16 * W) 16 ∧ RowOk y 2 q Q sy (16 * W) 16

node_values (h : Facts cx tid q r Q c x y o n W T sc sx sy so) in (params c x y o n W T p44 sc sx sy so).env cx tid
end

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def E : KernelSummary := elemSummary (params 0 0 0 0 0 0 0 0 0 0 0 0).specs

/-- The launch: parameter values and preconditions. Shapes are variables. The condition `c` has one byte
per element and row stride `sc` in bytes; the inputs `x` and `y` and the output `o` have 16-bit elements
and row strides `sx`, `sy`, `so` in elements. -/
structure T16WLaunch (L : Launch 𝕜) (G : ℕ) (c x y o n W T p44 sc sx sy so : ℤ) : Prop where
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
  sc8 : sc % 8 = 0
  sx8 : sx % 8 = 0
  sy8 : sy % 8 = 0
  so8 : so % 8 = 0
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
  xEnd : x + 2 * ((T / W) * sx) + 16 * W + 64 < 2 ^ 62
  yEnd : y + 2 * ((T / W) * sy) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepC : c + (T / W) * sc + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ c
  sepX : x + 2 * ((T / W) * sx) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x
  sepY : y + 2 * ((T / W) * sy) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ y

/-- One of the two kernels' bodies. -/
def IsBody (b : Stmt) : Prop := b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

theorem T16WLaunch.loaded (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) : (params c x y o n W T p44 sc sx sy so).Loaded L G := by
  launch_loaded hL

theorem facts (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin 256)
    (ht : 256 * (cc.val : ℤ) + i.val < T) :
    Facts cc.val i.val ((256 * (cc.val : ℤ) + i.val) / W) ((256 * (cc.val : ℤ) + i.val) % W) (T / W) c x y o n W T sc sx sy so := by
  launch_facts hL cc i ht

/-- The launch fits the windows that `kernel` records, if every condition byte of the rows is an integer: the tail tests them. -/
theorem fits (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (hcond : ∀ q k : ℕ, q * W < T → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z)) :
    kernel.Fits (params c x y o n W T p44 sc sx sy so) L G M₀ o n W T so 2 16 := by
  launch_fits_threads hL
  intro cc i ht
  have h := facts hL cc i ht
  have henv := hL.loaded.env cc i
  have hf := h; simp only [Facts, ThreadOk, RowOk] at hf
  have hq : (256 * (cc.val : ℤ) + i.val) / W * W < T := lt_of_le_of_lt (Int.ediv_mul_le _ (by omega)) ht
  have sepC := hL.sepC; have sepX := hL.sepX; have sepY := hL.sepY
  generalize (256 * (cc.val : ℤ) + i.val) / W = q at *
  generalize (256 * (cc.val : ℤ) + i.val) % W = r at *
  split_ok 8 henv h
  intro j hj hjn
  replace hj : j < 8 := hj
  replace hjn : 8 * r + (j : ℤ) < n := hjn
  lift q to ℕ using by omega
  lift r to ℕ using by omega
  obtain ⟨z, hz⟩ := hcond q (8 * r + j) hq (by push_cast; omega)
  interval_cases j <;> exact Sol.F32W.gTerm_bool (dec_of_val henv (by value h) (by push_cast; ring)) (by omega) hz

end

/-- A full window's stored 32-bit cell: its low element is the choice by condition byte `s0 - 0x7770`
of the word `cw` between the low halves of the input cells `xw` and `yw`, its high element the choice by
byte `s1 - 0x7770` between their high halves. -/
def vtW (s0 s1 : ℤ) (cw xw yw : SymTerm) : SymTerm :=
  .app2 (.packD .b32) (utV s0 cw (.app1 (.lo .b32) xw) (.app1 (.lo .b32) yw))
    (utV s1 cw (.app1 (.hi .b32) xw) (.app1 (.hi .b32) yw))

section

variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

/-- The spec for a full window's 32-bit output cell: with `s = 0x7770 + 2 h`, bytes `2 h` and `2 h + 1`
of the condition's 32-bit word at `Cw` choose, for its low and high 16-bit elements, between the
halves of the input cells at `X` and `Y`. -/
def vecSpec (s Cw X Y : ℤ) : SymTerm := vtW s (s + 1) (cell32 (.const Cw)) (cell32 (.const X)) (cell32 (.const Y))

/-- The spec for a tail window's 16-bit output element: the condition byte at `Cb` chooses between the
16-bit input elements at `X` and `Y`. -/
def tailSpec (Cb X Y : ℤ) : SymTerm := utT (cell8 (.const Cb)) (cell16 (.const X)) (cell16 (.const Y))

/-- Every byte at least 8 bytes away from the output rows is unchanged, if every condition byte is an integer. -/
theorem unchanged {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init b L regs M₀) g_f)
    (hfin : g_f.Finished)
    (hcond : ∀ q k : ℕ, q * W < T → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (z : ℕ) (hz : (z : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ z) : g_f.global.rd z = M₀.rd z :=
  (Split.cells (check hb) (fits hL M₀ hcond) hdisj hle8 hfit regs hrun hfin).2.2 z hz

/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working threads and
enough CTAs (`R W ≤ 256 G`), and every condition byte `c + q sc + k` (`q < R`, `k < n`) an integer,
element `k` of row `q` ends correct. In a full window it sits in the 32-bit output cell
`o + 2 q so + 4 (k / 2)`, packed with its neighbor; that cell equals the spec in which bytes
`2 ((k / 2) mod 2)` and `2 ((k / 2) mod 2) + 1` of the condition's 32-bit word at `c + q sc + 4 (k / 4)`
choose between halves of the input cells at the same offsets. In the tail window it is the 16-bit cell
`o + 2 q so + 2 k`, the choice by the condition's byte at `c + q sc + k` between the 16-bit input
elements at the same offsets. -/
theorem where16_every_element {b : Stmt} (hb : IsBody b) (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init b L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  have hcond' (q k : ℕ) (h : q * W < T) := hcond q k (by exact_mod_cast lt_of_mul_lt_mul_right (hT ▸ h) (by have := hL.W1; omega))
  every_element 8 2 from (check hb) (fits hL M₀ hcond') [vecSpec, tailSpec, vtW, F32W.utT, F32W.utV] []

/-- The bf16 kernel's instance of `where16_every_element`. -/
theorem where_bf16_every_element (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.T16WBody.whrB L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) :=
  where16_every_element (Or.inl rfl) hL M₀ hdisj hle8 hfit regs hrun hfin R hT hn8 hG hcond q k hq hk

/-- The fp16 kernel's instance of `where16_every_element`. -/
theorem where_f16_every_element (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so)
    (M₀ : Mem 𝕜) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.T16WBody.whrH L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (hcond : ∀ q k : ℕ, q < R → (k : ℤ) < n → ∃ z, M₀.load (c + (q : ℤ) * sc + (k : ℤ)).toNat .w8 = some (.int z))
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * ((k / 2 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec (30576 + 2 * (((k / 2) % 2 : ℕ) : ℤ)) (c + (q : ℤ) * sc + 4 * ((k / 4 : ℕ) : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 4 * ((k / 2 : ℕ) : ℤ)) (y + 2 * ((q : ℤ) * sy) + 4 * ((k / 2 : ℕ) : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec (c + (q : ℤ) * sc + (k : ℤ))
          (x + 2 * ((q : ℤ) * sx) + 2 * (k : ℤ)) (y + 2 * ((q : ℤ) * sy) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) :=
  where16_every_element (Or.inr rfl) hL M₀ hdisj hle8 hfit regs hrun hfin R hT hn8 hG hcond q k hq hk

end

end Sol.T16W
#print axioms Sol.T16W.where_bf16_every_element
#print axioms Sol.T16W.where_f16_every_element
