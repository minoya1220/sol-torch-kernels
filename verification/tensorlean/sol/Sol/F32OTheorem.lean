import Sol.F32OSound
import Sol.F32Theorem

/-!
# fp32 two-input elementwise kernels with two outer dimensions, for every shape meeting the launch preconditions

`binop_o2_symbolic`: for any grid size, row count, row length, window count, outer sizes, pointers
and strides that satisfy `F32OLaunch` (inputs strided in both outer dimensions, output dense across
them: `so1 = S0 so`), every finished run of a kernel whose paths match the records
(`PathsOk bd ut`) leaves each output element equal to `ut` of the matching inputs, and memory away
from the output unchanged.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32O
open N Sol.AddConc IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW t_eq cell32 lo64 hi64 BCongr paramOk
  mkDec mkDec_sound elem64 vecSpec tailSpec env0 cell32_congr lo64_congr hi64_congr const_ev elem64_lo elem64_hi width_pos)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm}

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

theorem launchFits (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.S01; have := hL.S02; have := hL.S10; have := hL.S11
  have := hL.sa00; have := hL.sa01; have := hL.sa10; have := hL.sa11
  have := hL.sb00; have := hL.sb01; have := hL.sb10; have := hL.sb11
  have := hL.so0; have := hL.so1'; have := hL.so10; have := hL.so11
  have hTW := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W)
  have hTWS := Int.ediv_nonneg hTW (by omega : (0 : ℤ) ≤ S0)
  have hab : 0 ≤ 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) := by
    have := Int.mul_nonneg (by omega : (0 : ℤ) ≤ S0 - 1) hL.sa00
    have := Int.mul_nonneg hTWS hL.sa10; omega
  have hbb : 0 ≤ 4 * ((S0 - 1) * sb0 + ((T / W) / S0) * sb1) := by
    have := Int.mul_nonneg (by omega : (0 : ℤ) ≤ S0 - 1) hL.sb00
    have := Int.mul_nonneg hTWS hL.sb10; omega
  have hoo : 0 ≤ 4 * ((T / W) * so) := by have := Int.mul_nonneg hTW hL.so0; omega
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pS0 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pS1 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa0 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa1 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb0 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb1 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso1 (by omega) (by simp only [Width.bits]; omega)


theorem thW_width {s : Sh} {sw : SymGlobalWrite} (h : sw ∈ thW ut s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shapeO a b o n W T S0 sa0 sa1 sb0 sb1 so c i)

theorem hstvAll (hP : PathsOk bd ut) (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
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
    rw [evalV hL M₀ c i (e79 hW), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFactsO hW; have hr := rFactsO hW
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ 0 ≤ (SH c i).q * so ∧
    0 ≤ off S0 sa0 sa1 (SH c i).q ∧ off S0 sa0 sa1 (SH c i).q ≤ (S0 - 1) * sa0 + ((T / W) / S0) * sa1 ∧
    0 ≤ off S0 sb0 sb1 (SH c i).q ∧ off S0 sb0 sb1 (SH c i).q ≤ (S0 - 1) * sb0 + ((T / W) / S0) * sb1 := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have oa := off_le (s0 := sa0) (s1 := sa1) hL.S01 hL.sa00 hL.sa10 hq.1 hqle
  have ob := off_le (s0 := sb0) (s1 := sb1) hL.S01 hL.sb00 hL.sb10 hq.1 hqle
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_nonneg hq.1 hL.so0, oa.1, oa.2, ob.1, ob.2⟩

theorem hrsiAll (hP : PathsOk bd ut) (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, u₁, _, wb⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFactsO (preW hL c₁ i₁ ht₁)
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a` or `b`
  have hin : ∃ x, sr.addr.eval (envIO (SH c₂ i₂) (xO a b S0 sa0 sa1 sb0 sb1 so1)) = some x ∧ InRows (SH c₂ i₂) x sr.width ∧
      (SH c₂ i₂).t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := vecR_mem hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := tailR_mem hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFactsO (preW hL c₂ i₂ ht₂)
  have hA : (SH c₂ i₂).A = a + 4 * off S0 sa0 sa1 (SH c₂ i₂).q := by
    show a + 4 * off S0 sa0 sa1 (SH c₂ i₂).q + 4 * ((SH c₂ i₂).q * 0) = _; simp
  have hB : (SH c₂ i₂).B = b + 4 * off S0 sb0 sb1 (SH c₂ i₂).q := by
    show b + 4 * off S0 sb0 sb1 (SH c₂ i₂).q + 4 * ((SH c₂ i₂).q * 0) = _; simp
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


theorem honeAll (hP : PathsOk bd ut) (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩


theorem vecVal_spec (hu : BCongr 𝕜 ut) (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWO (SH c i) (xO a b S0 sa0 sa1 sb0 sb1 so1)) {j : ℕ} (hj : j < 4) :
    ((vecVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  have hp := ptrFactsO hW
  interval_cases j
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e62 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e73 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e62 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e73 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_lo (by omega), elem64_lo (by omega)]
    apply hu <;> apply lo64_congr
    · rw [evalV hL M₀ c i (e83 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e84 hW), const_ev]; congr 2; try (push_cast; ring)
  · simp only [vecSpec]; rw [elem64_hi (by omega), elem64_hi (by omega)]
    apply hu <;> apply hi64_congr
    · rw [evalV hL M₀ c i (e83 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e84 hW), const_ev]; congr 2; try (push_cast; ring)

theorem tailVal_spec (hu : BCongr 𝕜 ut) (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreWO (SH c i) (xO a b S0 sa0 sa1 sb0 sb1 so1)) {j : ℕ} (hj : j < 4) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ)) ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  interval_cases j
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e62 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e73 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e104 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e105 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e83 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e84 hW), const_ev]; congr 2; try (push_cast; ring)
  · apply hu <;> apply cell32_congr
    · rw [evalV hL M₀ c i (e108 hW), const_ev]; congr 2; try (push_cast; ring)
    · rw [evalV hL M₀ c i (e109 hW), const_ev]; congr 2; try (push_cast; ring)

theorem vecW_get {s : Sh} {X : Ext} (h : PreWO s X) {j : ℕ} (hj : j < 4) : ∃ sw ∈ vecW ut, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envIO s X) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals ut).getD j n10 := by
  have hmem : (vecW ut)[j]'(by simp [vecW]; omega) ∈ vecW ut := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n79.eval _ = _; rw [e79 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n80.eval _ = _; rw [e80 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n81.eval _ = _; rw [e81 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n82.eval _ = _; rw [e82 h]; ring_nf, rfl⟩

theorem tailW_get {s : Sh} {X : Ext} (h : PreWO s X) {m j : ℕ} (hj : j < m) (hj7 : j < 4) : ∃ sw ∈ (tailW ut).take m,
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ sw.addr.eval (envIO s X) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧
      sw.val = (tailVals ut).getD j n10 := by
  have hmem : (tailW ut)[j]'(by simp [tailW]; omega) ∈ (tailW ut).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n76.eval _ = _; rw [e76 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n103.eval _ = _; rw [e103 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n106.eval _ = _; rw [e106 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n107.eval _ = _; rw [e107 h]; ring_nf, rfl⟩

/-- **An fp32 two-input elementwise kernel with two outer dimensions, for every launch satisfying
`F32OLaunch`.** Thread `(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window
`r = t % W`; its output row starts at byte `P = o + 4 q so`, its input rows at
`A = a + 4 off S0 sa0 sa1 q` and `B = b + 4 off S0 sb0 sb1 q`, where
`off S0 s0 s1 q = (q mod S0) s0 + (q / S0) s1`.

1. Full window (`t < T`, `4 r + 4 ≤ n`): each output element `4 r + j` (`j < 4`) ends at
   `P + 16 r + 4 j` holding `ut` of the input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`,
   read as halves of the 64-bit words that hold them.
2. Tail window (`t < T`, `n < 4 r + 4`): each element `4 r + j < n` ends at `P + 16 r + 4 j`
   holding `ut` of the 32-bit input elements at `A + 16 r + 4 j` and `B + 16 r + 4 j`.
3. Every byte at least 8 bytes outside `[o, o + 4 (T / W) so + 16 W)` is unchanged.

Assumptions: `F32OLaunch` (launch shape, parameter values, alignment, no overflow, output apart
from the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem binop_o2_symbolic (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 4 * (SH c i).r + 4 ≤ n →
      ∀ j : ℕ, j < 4 → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 4 * (SH c i).r + 4 →
      ∀ j : ℕ, 4 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 16 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 16 * (SH c i).r + 4 * (j : ℤ))
            ((SH c i).B + 16 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite2 28 36) (fun c i => mkDec (thTbl (SH c i))) (fun c i => thRes bd (SH c i))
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
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW ut (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ u, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree sw.width u v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (preT hL c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW ut (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (preT hL c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun u hu => by exact hag u (by rw [← hv]; exact hu)⟩
  -- the address of a work thread's write runs
  have runs : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (z : ℤ),
      sw.guard = .const 1 → sw.addr.eval (envIO (SH c i) (xO a b S0 sa0 sa1 sb0 sb1 so1)) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := vecW_get hW hj
    have hp := ptrFactsO hW; have hr := rFactsO hW
    have hmem : sw ∈ thW ut (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_pos (by have : (SH c i).n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, vecVal_spec hU hL M₀ c i hW hj]; exact hu
  · have hW := preW hL c i ht
    have hp := ptrFactsO hW; have hr := rFactsO hW
    have hnn : (SH c i).n = n := rfl
    have hlen : j < tailLen (SH c i) := by unfold tailLen; omega
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := tailW_get hW hlen (by omega)
    have hmem : sw ∈ thW ut (SH c i) := by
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
    have hr := rFactsO (preW hL c i ht)
    have hWW : (SH c i).W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 4 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 32-bit output cell
`o + 4 q so + 4 k`, equal to the spec on the input elements at byte `a + 4 off S0 sa0 sa1 q + 4 k` and
`b + 4 off S0 sb0 sb1 q + 4 k`: read as halves of
64-bit words in a full window, as 32-bit cells in the tail window. -/
theorem binop_o2_every_element (hP : PathsOk bd ut) (hU : BCongr 𝕜 ut)
    (hL : F32OLaunch L G a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 4 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (4 * (k / 4 : ℕ) + 4 ≤ n → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 4 * (k / 4 : ℕ) + 4 → ∃ v,
      g_f.global.rd (o + 4 * ((q : ℤ) * so) + 4 * (k : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (tailSpec ut (a + 4 * off S0 sa0 sa1 (q : ℤ) + 4 * (k : ℤ)) (b + 4 * off S0 sb0 sb1 (q : ℤ) + 4 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) := by
  obtain ⟨hvec, htail, -⟩ := binop_o2_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hW1 := hL.W1
  have hk8 : ((k / 4 : ℕ) : ℤ) < W := by have : (k : ℤ) < 4 * W := by omega
                                         omega
  set t : ℕ := q * W.toNat + k / 4 with ht
  have htW : (t : ℤ) = q * W + (k / 4 : ℕ) := by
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
  have hsr : (SH c i).r = (k / 4 : ℕ) := by
    show (SH c i).t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hk8]
  have hP : (SH c i).P = o + 4 * ((q : ℤ) * so) := by show o + 4 * ((SH c i).q * so) = _; rw [hsq]
  have hA : (SH c i).A = a + 4 * off S0 sa0 sa1 (q : ℤ) := by
    show a + 4 * off S0 sa0 sa1 (SH c i).q + 4 * ((SH c i).q * 0) = _; rw [hsq]; simp
  have hB : (SH c i).B = b + 4 * off S0 sb0 sb1 (q : ℤ) := by
    show b + 4 * off S0 sb0 sb1 (SH c i).q + 4 * ((SH c i).q * 0) = _; rw [hsq]; simp
  have htT : (SH c i).t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) (k % 4) (by omega)
    have hoff : 16 * (SH c i).r + 4 * ((k % 4 : ℕ) : ℤ) = 4 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, hoff, hA, hB] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 4)
      (by rw [hsr]; push_cast; omega)
    have hoff : 16 * (SH c i).r + 4 * ((k % 4 : ℕ) : ℤ) = 4 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, add_assoc, hoff, hA, hB] at hag
    exact ⟨v, hrd, hag⟩

end
end Sol.F32O

#print axioms Sol.F32O.binop_o2_symbolic
#print axioms Sol.F32O.binop_o2_every_element
