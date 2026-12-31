import Sol.B16NSound
import Sol.UsBTheorem
import Sol.AddSymTheorem
import Sol.ValueCongr

/-!
# 16-bit two-input elementwise kernels with a strided first input and a contiguous second input

`binn_b16_symbolic` and `binn_b16_every_element`: the kernel the builder compiles when the first input's
stride along the row is neither 0 nor 1 and the second input is contiguous (`row_steps = (None, 1)`). It
is the `B16M` kernel with the inputs' parameters exchanged, and the statements are `B16M`'s with the
same names: `a`, `sa` are the CONTIGUOUS input's pointer and row stride (the second torch input,
parameters 8 and 44) and `b`, `sb`, `ssb` the STRIDED input's (the first torch input, parameters 0, 40
and 52). So in `vt c y z` the cell `c` is the second torch input's and `y`, `z` the first torch input's
elements, and in `bt x y` the first argument is the second torch input's element. A kernel instance
supplies its body, `bt`, `vt` and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.B16N
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun shape t_eq paramOk env0 const_ev)
open Sol.UnSym (cell16_congr width_pos)
open Sol.AddSym (BCongr)
open Sol.UsB (PreS Sh.AS envIS cell16)
open Sol.AddSym (Sh.A cell32 cell32_congr)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt : SymTerm → SymTerm → SymTerm} {vt : SymTerm → SymTerm → SymTerm → SymTerm}

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def TCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y z x' y' z' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
      z.evalVal env M = z'.evalVal env' M → (u x y z).evalVal env M = (u x' y' z').evalVal env' M

/-- The spec for a 32-bit output cell of a full window: `vt` of the contiguous input's 32-bit cell at byte
address `A` and the strided input's 16-bit elements at `B₁` (the low half's) and `B₂` (the high half's). -/
def vecSpec (vt : SymTerm → SymTerm → SymTerm → SymTerm) (A B₁ B₂ : ℤ) : SymTerm :=
  vt (cell32 (.const A)) (cell16 (.const B₁)) (cell16 (.const B₂))
/-- The spec for a 16-bit output element: `bt` of the input elements at byte addresses `A` and `B`. -/
def tailSpec (bt : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := bt (cell16 (.const A)) (cell16 (.const B))

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssb : ℤ}

theorem launchFits (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.p360; have := hL.p361
  have := hL.sa0; have := hL.sb0; have := hL.so0; have := hL.sa1; have := hL.sb1; have := hL.so1
  have := hL.ssb0; have := hL.ssb1
  have hssb : 0 ≤ 2 * ((8 * W) * ssb) := by have := hL.ssb0; positivity
  have hab : 0 ≤ 2 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 2 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 2 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pssb (by omega) (by simp only [Width.bits]; omega)


theorem thW_width {s : Sh} {sw : SymGlobalWrite} (h : sw ∈ thW bt vt s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tail7W, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shape a o o n W T sa so so c i)

theorem hstvAll (hP : PathsOk bd bt vt) (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes bd (SH c i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hb p hp _ j hj
  rw [(thRes_spec hP (preT hL c i)).2.2.2.1] at hb
  unfold thB at hb
  split_ifs at hb with h1 h2
  · cases hb
  · have hW := preW hL c i (by have : (SH c i).T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rw [evalV hL M₀ c i (e61 hW b sb ssb), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW; have hr := rFacts hW
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ (SH c i).q * sa ≤ (T / W) * sa ∧
      0 ≤ (SH c i).q * so ∧ 0 ≤ (SH c i).q * sa ∧ (SH c i).q * sb ≤ (T / W) * sb ∧ 0 ≤ (SH c i).q * sb := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0, Int.mul_le_mul_of_nonneg_right hqle hL.sb0,
    Int.mul_nonneg hq.1 hL.sb0⟩

theorem hrsiAll (hP : PathsOk bd bt vt) (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁)
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a`
  have hin : ∃ x, sr.addr.eval (envIN (SH c₂ i₂) b sb ssb) = some x ∧
      InRows (SH c₂ i₂) b sb ssb x sr.width ∧
      (SH c₂ i₂).t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := vecR_mem hW (preSB hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)) hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := tailR_mem hW (preSB hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)) hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂)
  have hA : (SH c₂ i₂).A = a + 2 * ((SH c₂ i₂).q * sa) := rfl
  have hB : Sh.AS (SH c₂ i₂) b sb = b + 2 * ((SH c₂ i₂).q * sb) := rfl
  have hWW : (SH c₂ i₂).W = W := rfl
  have hW1 : (SH c₁ i₁).W = W := rfl
  have hsepA := hL.sepA
  have hsepB := hL.sepB
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi
    · rw [hA] at hi
      omega
    · unfold UsB.InRows at hi
      rw [hB, hWW] at hi
      omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega


theorem honeAll (hP : PathsOk bd bt vt) (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩


theorem vecVal_spec (hq : TCongr 𝕜 vt) (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) (hS : PreS (SH c i) b sb ssb)
    {j : ℕ} (hj : j < 4) :
    ((vecVals vt).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec vt ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))).evalVal env0 M₀ := by
  interval_cases j
  · show SymTerm.evalVal _ _ (vk vt n54 n79 n81) = _
    unfold vk vecSpec
    apply hq
    · apply cell32_congr; rw [evalV hL M₀ c i (e54 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e79 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e81 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (vk vt n67 n82 n83) = _
    unfold vk vecSpec
    apply hq
    · apply cell32_congr; rw [evalV hL M₀ c i (e67 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e82 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e83 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (vk vt n68 n84 n85) = _
    unfold vk vecSpec
    apply hq
    · apply cell32_congr; rw [evalV hL M₀ c i (e68 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e84 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e85 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · show SymTerm.evalVal _ _ (vk vt n69 n86 n87) = _
    unfold vk vecSpec
    apply hq
    · apply cell32_congr; rw [evalV hL M₀ c i (e69 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e86 hW hS), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e87 hW hS), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hb : BCongr 𝕜 bt) (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) (hS : PreS (SH c i) b sb ssb)
    {j : ℕ} (hj : j < 7) :
    ((tailVals bt).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec bt ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ))
        (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))).evalVal env0 M₀ := by
  interval_cases j
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e54 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e79 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e129 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e132 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e67 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e136 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e138 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e141 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e68 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e145 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e148 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e151 hW hS), const_ev]; congr 2; try (push_cast; ring)
  · apply hb
    · apply cell16_congr; rw [evalV hL M₀ c i (e69 hW b sb ssb), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [evalV hL M₀ c i (e155 hW hS), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {s : Sh} (h : PreW s) {b sb ssb : ℤ} {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW vt, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envIN s b sb ssb) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧
      sw.val = (vecVals vt).getD j n10 := by
  have hmem : (vecW vt)[j]'(by simp [vecW]; omega) ∈ vecW vt := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n61.eval _ = _; rw [e61 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n63.eval _ = _; rw [e63 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n64.eval _ = _; rw [e64 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n66.eval _ = _; rw [e66 h]; ring_nf, rfl⟩

theorem tailW_get {s : Sh} (h : PreW s) {b sb ssb : ℤ} {m j : ℕ} (hj : j < m) (hj7 : j < 7) : ∃ sw ∈ (tail7W bt).take m,
    sw.guard = .const 1 ∧ sw.width = .w16 ∧ sw.addr.eval (envIN s b sb ssb) = some (s.P + 16 * s.r + 2 * (j : ℤ)) ∧
      sw.val = (tailVals bt).getD j n10 := by
  have hmem : (tail7W bt)[j]'(by simp [tail7W]; omega) ∈ (tail7W bt).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tail7W]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n58.eval _ = _; rw [e58 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n128.eval _ = _; rw [e128 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n133.eval _ = _; rw [e133 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n137.eval _ = _; rw [e137 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n142.eval _ = _; rw [e142 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n147.eval _ = _; rw [e147 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n152.eval _ = _; rw [e152 h]; ring_nf, rfl⟩


/-- **A 16-bit two-input kernel with a strided first input and a contiguous second input, for every
launch satisfying `B16NLaunch`.** (`a` is the contiguous input, `b` the strided one.) Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and
window `r = t % W`; its output row starts at byte `P = o + 2 q so`, its input rows at `A = a + 2 q sa`
and `B = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` ends holding `vt`
   of the contiguous input's 32-bit cell at `A + 16 r + 4 j` (elements `8 r + 2 j` and `8 r + 2 j + 1`) and
   the strided input's elements `8 r + 2 j` and `8 r + 2 j + 1` (at `B + 2 (8 r + 2 j) ssb` and the next).
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `bt` of the input elements at `A + 16 r + 2 j` and `B + 2 (8 r + j) ssb`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `B16NLaunch` (launch shape, parameter values, the contiguous input and the output aligned, no
overflow, output apart from both inputs' rows); the initial memory's cells are disjoint, at most 8
bytes, and fit their width. -/
theorem binn_b16_symbolic (hP : PathsOk bd bt vt) (hB : BCongr 𝕜 bt) (hQ : TCongr 𝕜 vt)
    (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec vt ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j) * ssb))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + 2 * j + 1) * ssb))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec bt ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ))
          (Sh.AS (SH c i) b sb + 2 * ((8 * (SH c i).r + j) * ssb))).evalVal env0 M₀ = some u →
          Val.Agree .w16 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite 28) (fun c i => mkDec (thTbl (SH c i))) (fun c i => thRes bd (SH c i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) hP.nc
    (fun c i => regMap hL M₀ c i)
    (fun c i => mkDec_sound (thTbl_sound hL M₀ c i))
    (fun c i => (thRes_spec hP (preT hL c i)).1)
    (fun c i a w _ v hv => hfit a w v hv)
    (hstvAll hP hL M₀)
    (fun c i g hg => by rw [(thRes_spec hP (preT hL c i)).2.2.2.2] at hg; cases hg)
    regs hdisj hle8 (hrsiAll hP hL M₀ hle8) (honeAll hP hL M₀)
    (fun c i sw hsw => by
      rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
      have := thW_width hsw; omega)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  -- a write of thread `(c, i)` that runs at `x` leaves its own value there
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW bt vt (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree sw.width u v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (preT hL c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW bt vt (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  -- the address of a work thread's write runs
  have runs : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envIN (SH c i) b sb ssb) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    obtain ⟨sw, hm, hg, hw, ha, hv'⟩ := vecW_get (b := b) (sb := sb) (ssb := ssb) hW hj
    have hp := ptrFacts hW; have hr := rFacts hW
    have hmem : sw ∈ thW bt vt (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_pos (by have : (SH c i).n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv', vecVal_spec hQ hL M₀ c i hW (preSB hL c i ht) hj]; exact hu
  · have hW := preW hL c i ht
    have hp := ptrFacts hW; have hr := rFacts hW
    have hnn : (SH c i).n = n := rfl
    have hlen : j < tailLen (SH c i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv'⟩ := tailW_get (b := b) (sb := sb) (ssb := ssb) hW hlen (by omega)
    have hmem : sw ∈ thW bt vt (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_neg (by omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv', tailVal_spec hB hL M₀ c i hW (preSB hL c i ht) (by omega)]; exact hu
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
    obtain ⟨ht, l, u, _, wb⟩ := write_range hL M₀ c i hsw hry
    have rb := rowBounds hL c i ht
    have hr := rFacts (preW hL c i ht)
    have hWW : (SH c i).W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour, the cell being `vt`
of the contiguous input's 32-bit cell at `a + 2 q sa + 4 (k / 2)` and the strided input's elements
`2 (k / 2)` and `2 (k / 2) + 1` (element `m` at `b + 2 q sb + 2 m ssb`); in the tail window it is the
16-bit cell `o + 2 q so + 2 k`, equal to `bt` of the contiguous input's element at `a + 2 q sa + 2 k` and the
second input's element `k`. -/
theorem binn_b16_every_element (hP : PathsOk bd bt vt) (hB : BCongr 𝕜 bt) (hQ : TCongr 𝕜 vt)
    (hL : B16NLaunch L G a b o n W T p36 sa sb so ssb) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vt (a + 2 * ((q : ℤ) * sa) + 4 * ((k / 2 : ℕ) : ℤ))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) : ℤ) * ssb))
          (b + 2 * ((q : ℤ) * sb) + 2 * ((2 * (k / 2 : ℕ) + 1 : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec bt (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * ((k : ℤ) * ssb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := binn_b16_symbolic hP hB hQ hL M₀ hdisj hle8 hfit regs hrun hfin
  have hW1 := hL.W1
  have hk8 : ((k / 8 : ℕ) : ℤ) < W := by have : (k : ℤ) < 8 * W := by omega
                                         omega
  set t : ℕ := q * W.toNat + k / 8 with ht
  have htW : (t : ℤ) = q * W + (k / 8 : ℕ) := by
    rw [ht]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hsize : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have htR : (t : ℤ) < R * W := by
    rw [htW]
    have : ((q : ℤ) + 1) * W ≤ R * W := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [add_mul, one_mul] at this; omega
  have htG : t < 256 * G := by have : (t : ℤ) < 256 * G := by omega
                               exact_mod_cast this
  let c : Fin L.nctaid.size := ⟨t / 256, by rw [hsize]; omega⟩
  let i : Fin E.ntid := ⟨t % 256, by show _ < 256; omega⟩
  have hst : (SH c i).t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH c i).q = q := by
    show (SH c i).t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hk8,
      zero_add]
  have hsr : (SH c i).r = (k / 8 : ℕ) := by
    show (SH c i).t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH c i).P = o + 2 * ((q : ℤ) * so) := by show o + 2 * ((SH c i).q * so) = _; rw [hsq]
  have hA : (SH c i).A = a + 2 * ((q : ℤ) * sa) := by show a + 2 * ((SH c i).q * sa) = _; rw [hsq]
  have hB' : Sh.AS (SH c i) b sb = b + 2 * ((q : ℤ) * sb) := by show b + 2 * ((SH c i).q * sb) = _; rw [hsq]
  have htT : (SH c i).t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hj : (k % 8) / 2 < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) ((k % 8) / 2) hj
    have hoff : 16 * (SH c i).r + 4 * (((k % 8) / 2 : ℕ) : ℤ) = 4 * ((k / 2 : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    have hi1 : 8 * (SH c i).r + 2 * (((k % 8) / 2 : ℕ) : ℤ) = ((2 * (k / 2 : ℕ) : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    have hi2 : 8 * (SH c i).r + 2 * (((k % 8) / 2 : ℕ) : ℤ) + 1 = ((2 * (k / 2 : ℕ) : ℕ) : ℤ) + 1 := by
      rw [hi1]
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc (SH c i).A, hoff, hA, hi2, hi1, hB'] at hag
    push_cast at hag ⊢
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 8)
      (by rw [hsr]; push_cast; omega)
    have hoff : 16 * (SH c i).r + 2 * ((k % 8 : ℕ) : ℤ) = 2 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    have hidx : 8 * (SH c i).r + ((k % 8 : ℕ) : ℤ) = (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc (SH c i).A, hoff, hidx, hA, hB'] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.B16N

#print axioms Sol.B16N.binn_b16_symbolic
#print axioms Sol.B16N.binn_b16_every_element
