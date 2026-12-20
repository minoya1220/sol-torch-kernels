import Sol.B16ASound
import Sol.AddSymTheorem

/-!
# 16-bit two-input kernels with a broadcast FIRST input are correct for every shape

`bcastA_b16_symbolic` and `bcastA_b16_every_element`: `B16BTheorem.lean`'s theorems for a bf16 or fp16
kernel whose FIRST input has row stride 0, so each row reads one 16-bit element of it. In `B16ALaunch`
and in these statements, `a`, `sa` (and `A`) name the vector input, which is the kernel's second
argument (parameters 8 and 44), and `b`, `sb` (and `bS`) the broadcast input, its first argument
(parameters 0 and 40). `vf j` and `ut` take the vector input's data first and the broadcast element
second. A kernel instance supplies its body, `ut` (tail windows), `vf` (one function per 32-bit output
cell of the vector path) and the path checks (`PathsOk`), which Lean decides.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.B16A
open N Sol.AddConc IntEval
open Sol.B16B (dupA bS preT_dupA)
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW rFacts ptrFacts mkDec checkRun of_checkRun envI
  cell32 cell16 BCongr paramOk env0 cell32_congr cell16_congr const_ev width_pos)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm} {vf : Nat → SymTerm → SymTerm → SymTerm}

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

theorem launchFits (hL : B16ALaunch L G a b o n W T p36 sa sb so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.p360; have := hL.p361
  have := hL.sa0; have := hL.sb0; have := hL.so0; have := hL.sa1; have := hL.sb1; have := hL.so1
  have hab : 0 ≤ 2 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 2 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 2 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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


theorem thW_width {s : Sh} {sw : SymGlobalWrite} (h : sw ∈ thW ut vf s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shape a b o n W T sa sb so c i)

theorem hstvAll (hP : PathsOk bd ut vf) (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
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
    rw [evalV hL M₀ c i (e61 hW.1), Option.some.injEq, Val.int.injEq] at hp
    have hpf : 0 ≤ (SH c i).P ∧ (SH c i).P + 16 * (SH c i).W + 64 < 2 ^ 62 ∧ _ := ptrFacts (s := dupA (SH c i)) hW.1
    have hr : 0 ≤ (SH c i).r ∧ (SH c i).r < (SH c i).W := rFacts (s := dupA (SH c i)) hW.1
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : B16ALaunch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ (SH c i).q * sa ≤ (T / W) * sa ∧ (SH c i).q * sb ≤ (T / W) * sb ∧
      0 ≤ (SH c i).q * so ∧ 0 ≤ (SH c i).q * sa ∧ 0 ≤ (SH c i).q * sb := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sb0, Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0,
    Int.mul_nonneg hq.1 hL.sb0⟩

theorem hrsiAll (hP : PathsOk bd ut vf) (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ : 0 ≤ (SH c₁ i₁).r ∧ (SH c₁ i₁).r < (SH c₁ i₁).W := rFacts (s := dupA (SH c₁ i₁)) (preW hL c₁ i₁ ht₁).1
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a` or `b`
  have hin : ∃ x, sr.addr.eval (envA (SH c₂ i₂)) = some x ∧ InRows (SH c₂ i₂) x sr.width ∧
      (SH c₂ i₂).t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := vecR_mem (preT hL c₂ i₂) hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := tailR_mem (preT hL c₂ i₂) hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ : 0 ≤ (SH c₂ i₂).r ∧ (SH c₂ i₂).r < (SH c₂ i₂).W := rFacts (s := dupA (SH c₂ i₂)) (preW hL c₂ i₂ ht₂).1
  have hA : (SH c₂ i₂).A = a + 2 * ((SH c₂ i₂).q * sa) := rfl
  have hB : bS (SH c₂ i₂) = b + 2 * ((SH c₂ i₂).q * sb) := rfl
  have hWW : (SH c₂ i₂).W = W := rfl
  have hW1 : (SH c₁ i₁).W = W := rfl
  have hsepA := hL.sepA; have hsepB := hL.sepB
  unfold InRows at hi
  rw [hA, hB] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi <;> omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega


theorem honeAll (hP : PathsOk bd ut vf) (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩


/-- The spec for 32-bit output cell `j` of a full window: `vf j` of the vector input's 32-bit cell at
byte address `A` and the broadcast 16-bit element at `B`. -/
def vecSpec (vf : Nat → SymTerm → SymTerm → SymTerm) (j : Nat) (A B : ℤ) : SymTerm :=
  vf j (cell32 (.const A)) (cell16 (.const B))
/-- The spec for a 16-bit output element: `ut` of the input elements at `A` and `B`. -/
def tailSpec (ut : SymTerm → SymTerm → SymTerm) (A B : ℤ) : SymTerm := ut (cell16 (.const A)) (cell16 (.const B))


theorem vecVal_spec (hv : ∀ j, BCongr 𝕜 (vf j)) (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWB (SH c i)) {j : ℕ} (hj : j < 4) :
    ((vecVals vf).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec vf j ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ := by
  have hBv := evalV hL M₀ c i (eB (preT hL c i) hW)
  interval_cases j
  · apply hv
    · apply cell32_congr; rw [evalV hL M₀ c i (e54 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [hBv, const_ev]
  · apply hv
    · apply cell32_congr; rw [evalV hL M₀ c i (e72 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [hBv, const_ev]
  · apply hv
    · apply cell32_congr; rw [evalV hL M₀ c i (e73 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [hBv, const_ev]
  · apply hv
    · apply cell32_congr; rw [evalV hL M₀ c i (e74 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · apply cell16_congr; rw [hBv, const_ev]

theorem tailVal_spec (hu : BCongr 𝕜 ut) (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWB (SH c i)) {j : ℕ} (hj : j < 7) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ := by
  have hBv := evalV hL M₀ c i (eB (preT hL c i) hW)
  interval_cases j
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e54 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e116 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e72 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e119 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e73 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e123 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]
  · apply hu <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e74 hW.1), const_ev]; congr 2; try (push_cast; ring)
    · rw [hBv, const_ev]

theorem vecW_get {s : Sh} (h : PreW (dupA s)) {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW vf, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envA s) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals vf).getD j n10 := by
  interval_cases j
  · exact ⟨⟨n10, n61, Width.w32, vf 0 (cell32 n54) (cell16 n71)⟩, by simp [vecW, cell32, cell16], rfl, rfl, by show n61.eval _ = _; rw [e61 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n63, Width.w32, vf 1 (cell32 n72) (cell16 n71)⟩, by simp [vecW, cell32, cell16], rfl, rfl, by show n63.eval _ = _; rw [e63 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n64, Width.w32, vf 2 (cell32 n73) (cell16 n71)⟩, by simp [vecW, cell32, cell16], rfl, rfl, by show n64.eval _ = _; rw [e64 h]; ring_nf, rfl⟩
  · exact ⟨⟨n10, n66, Width.w32, vf 3 (cell32 n74) (cell16 n71)⟩, by simp [vecW, cell32, cell16], rfl, rfl, by show n66.eval _ = _; rw [e66 h]; ring_nf, rfl⟩

theorem tailW_get {s : Sh} (h : PreW (dupA s)) {m j : ℕ} (hj : j < m) (hj7 : j < 7) : ∃ sw ∈ (tailW ut).take m,
    sw.guard = .const 1 ∧ sw.width = .w16 ∧ sw.addr.eval (envA s) = some (s.P + 16 * s.r + 2 * (j : ℤ)) ∧
      sw.val = (tailVals ut).getD j n10 := by
  have hmem : (tailW ut)[j]'(by simp [tailW]; omega) ∈ (tailW ut).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n58.eval _ = _; rw [e58 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n115.eval _ = _; rw [e115 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n117.eval _ = _; rw [e117 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n118.eval _ = _; rw [e118 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n120.eval _ = _; rw [e120 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n122.eval _ = _; rw [e122 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n124.eval _ = _; rw [e124 h]; ring_nf, rfl⟩

/-- **A 16-bit two-input kernel with a broadcast second input, for every launch satisfying
`B16ALaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 2 q so`, its vector input's row at `A = a + 2 q sa`,
and the row's one broadcast element is at `Bs = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): each of the 4 output cells `P + 16 r + 4 j` (elements
   `8 r + 2 j`, `8 r + 2 j + 1`) ends holding `vf j` of the vector input's cell at `A + 16 r + 4 j`
   and the 16-bit element at `Bs`.
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends at `P + 16 r + 2 j`
   holding `ut` of the vector input's element at `A + 16 r + 2 j` and the element at `Bs`.
3. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 16 W)` is unchanged.

Assumptions: `B16ALaunch` (launch shape, parameter values, alignment of the vector input and the
output, no overflow, output apart from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem bcastA_b16_symbolic (hP : PathsOk bd ut vf) (hU : BCongr 𝕜 ut) (hV : ∀ j, BCongr 𝕜 (vf j))
    (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec vf j ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ = some u →
          Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 2 * (j : ℤ)).toNat = some ⟨.w16, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 2 * (j : ℤ)) (bS (SH c i))).evalVal env0 M₀ = some u →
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
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW ut vf (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree sw.width u v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (preT hL c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW ut vf (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  -- the address of a work thread's write runs
  have runs : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envA (SH c i)) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := vecW_get hW.1 hj
    have hp : 0 ≤ (SH c i).P ∧ (SH c i).P + 16 * (SH c i).W + 64 < 2 ^ 62 ∧ (SH c i).P % 16 = 0 ∧ _ :=
      ptrFacts (s := dupA (SH c i)) hW.1
    have hr : 0 ≤ (SH c i).r ∧ (SH c i).r < (SH c i).W := rFacts (s := dupA (SH c i)) hW.1
    have hmem : sw ∈ thW ut vf (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_pos (by have : (SH c i).n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, vecVal_spec hV hL M₀ c i hW hj]; exact hu
  · have hW := preW hL c i ht
    have hp : 0 ≤ (SH c i).P ∧ (SH c i).P + 16 * (SH c i).W + 64 < 2 ^ 62 ∧ (SH c i).P % 16 = 0 ∧ _ :=
      ptrFacts (s := dupA (SH c i)) hW.1
    have hr : 0 ≤ (SH c i).r ∧ (SH c i).r < (SH c i).W := rFacts (s := dupA (SH c i)) hW.1
    have hnn : (SH c i).n = n := rfl
    have hlen : j < tailLen (SH c i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := tailW_get hW.1 hlen (by omega)
    have hmem : sw ∈ thW ut vf (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_neg (by omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, tailVal_spec hU hL M₀ c i hW (by omega)]; exact hu
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [(thRes_spec hP (preT hL c i)).2.1] at hsw
    obtain ⟨ht, l, u, _, wb⟩ := write_range hL M₀ c i hsw hry
    have rb := rowBounds hL c i ht
    have hr : 0 ≤ (SH c i).r ∧ (SH c i).r < (SH c i).W := rFacts (s := dupA (SH c i)) (preW hL c i ht).1
    have hWW : (SH c i).W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends correct: in a full window it
sits in the 32-bit output cell `o + 2 q so + 4 (k / 2)`, packed with its neighbour and equal to
`vf ((k % 8) / 2)` of the vector input's cell at the same offset and the row's broadcast element at
`b + 2 q sb`; in the tail window it is the 16-bit cell `o + 2 q so + 2 k`, equal to `ut` of the vector
input's element at the same offset and that broadcast element. -/
theorem bcastA_b16_every_element (hP : PathsOk bd ut vf) (hU : BCongr 𝕜 ut) (hV : ∀ j, BCongr 𝕜 (vf j))
    (hL : B16ALaunch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 4 * (k / 2 : ℕ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec vf ((k % 8) / 2) (a + 2 * ((q : ℤ) * sa) + 4 * (k / 2 : ℕ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb))).evalVal
          env0 M₀ = some u → Val.Agree .w16 u v) := by
  obtain ⟨hvec, htail, -⟩ := bcastA_b16_symbolic hP hU hV hL M₀ hdisj hle8 hfit regs hrun hfin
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
  have hB : bS (SH c i) = b + 2 * ((q : ℤ) * sb) := by show b + 2 * ((SH c i).q * sb) = _; rw [hsq]
  have htT : (SH c i).t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hj : (k % 8) / 2 < 4 := by omega
    obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) ((k % 8) / 2) hj
    have hoff : 16 * (SH c i).r + 4 * (((k % 8) / 2 : ℕ) : ℤ) = 4 * ((k / 2 : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, hoff, hA, hB] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 8)
      (by rw [hsr]; push_cast; omega)
    have hoff : 16 * (SH c i).r + 2 * ((k % 8 : ℕ) : ℤ) = 2 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, hoff, hA, hB] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.B16A

#print axioms Sol.B16A.bcastA_b16_symbolic
#print axioms Sol.B16A.bcastA_b16_every_element
