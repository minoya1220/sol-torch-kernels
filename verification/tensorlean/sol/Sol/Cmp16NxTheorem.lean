import Sol.Cmp16NxSound
import Sol.WarpEnv

/-!
# bf16 and fp16 comparison kernels with the first input strided and the second contiguous (bool output) are correct for every shape
meeting the launch preconditions

`cmp_b16_symbolic`: for any grid size, row count, row length, window count, pointers and row strides
that satisfy `Cmp16Launch`, every finished run of a kernel whose paths match the records
(`PathsOk bd c`) leaves each full window's two output words equal to the comparisons `c` of the
matching 16-bit inputs packed into bytes, each tail element's output byte equal to its comparison,
and memory away from the output unchanged. `pack4_val` and `byte_val` give those values as integers.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.Cmp16Nx
open N Sol.AddConc IntEval Sol.WarpEnv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : Fn2}

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa : ℤ}

theorem paramOk {off : Nat} {w : Width} {z : ℤ} (hl : MemRead.load L.param off w = some (.int z))
    (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hi : MemRead.intAt? L.param off w = some z := by simp [MemRead.intAt?, hl]
  refine ⟨by simp [ParamFits, hi], ?_, ?_⟩ <;> simp only [paramInt, hi, Option.getD_some]
  · exact h0
  · exact h1

theorem launchFits (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) : E.LaunchFits block L := by
  have := hL.G1; have := hL.bEnd; have := hL.aEnd; have := hL.oEnd
  have := hL.b0; have := hL.a0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.p360; have := hL.p361
  have := hL.sb0; have := hL.sa0; have := hL.so0; have := hL.sb1; have := hL.sa1; have := hL.so1
  have hbb : 0 ≤ 2 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hab : 0 ≤ 2 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hsa' : 0 ≤ 2 * ((8 * W) * ssa) := by have := hL.ssa0; positivity
  have hoo : 0 ≤ (T / W) * so := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pssa (by have := hL.ssa0; omega) (by have := hL.ssa1; simp only [Width.bits]; omega)


theorem thW_width {s : Sh} {sw : SymGlobalWrite} (h : sw ∈ thW ut s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Width.bytes]
  · have h' := List.mem_of_mem_take h
    simp only [tailW, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Width.bytes]

local notation "SH" c:max i:max => (shape a b o n W T sa sb so ssa c i)

theorem hstvAll (hP : PathsOk bd ut) (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ bb ∈ (thRes bd (SH c i)).stvBases, ∀ p : Nat,
      bb.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bb.len, p + j * bb.width.bytes < 2 ^ 64 := by
  intro bb hb p hp _ j hj
  rw [(thRes_spec hP (preT hL c i)).2.2.2.1] at hb
  unfold thB at hb
  split_ifs at hb with h1 h3
  · cases hb
  · have hW := preW hL c i (by have : (SH c i).T = T := rfl; omega)
    simp only [vecB, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rw [evalV hL M₀ c i (e59 hW), Option.some.injEq, Val.int.injEq] at hp
    have hpf := ptrFacts hW; have hr := rFacts hW
    simp only [Width.bytes] at hj ⊢
    have : (p : ℤ) + j * 4 < 2 ^ 64 := by omega
    exact_mod_cast this
  · cases hb

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).t < T) :
    (SH c i).q * so ≤ (T / W) * so ∧ (SH c i).q * sb ≤ (T / W) * sb ∧ (SH c i).q * sa ≤ (T / W) * sa ∧
      0 ≤ (SH c i).q * so ∧ 0 ≤ (SH c i).q * sb ∧ 0 ≤ (SH c i).q * sa := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sb0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sa0, Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sb0,
    Int.mul_nonneg hq.1 hL.sa0⟩

theorem hrsiAll (hP : PathsOk bd ut) (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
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
  -- the read lies in a row of `a` or `b`
  have hin : ∃ x, sr.addr.eval (envI (SH c₂ i₂)) = some x ∧ InRows (SH c₂ i₂) x sr.width ∧
      (SH c₂ i₂).t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h3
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
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂)
  have hB : (SH c₂ i₂).B = b + 2 * ((SH c₂ i₂).q * sb) := rfl
  have hA : (SH c₂ i₂).A = a + 2 * ((SH c₂ i₂).q * sa) := rfl
  have hWW : (SH c₂ i₂).W = W := rfl
  have hW1 : (SH c₁ i₁).W = W := rfl
  have hsepB := hL.sepB; have hsepA := hL.sepA
  have hmA := Int.mul_le_mul_of_nonneg_right (show 8 * (SH c₂ i₂).r + 7 ≤ 8 * W by omega) hL.ssa0
  unfold InRows at hi
  have hssb : (SH c₂ i₂).ssa = ssa := rfl
  rw [hB, hA, hssb] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi <;> omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega


theorem honeAll (hP : PathsOk bd ut) (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (preT hL c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (preT hL c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩


/-- The spec for one output word: the four comparisons `c` of the first input's 16-bit elements
`k0 + i`, `i < 4`, at `A + 2 ((k0 + i) ssa)`, with the second input's elements at byte addresses `B + 2 i`
(read as halves of the 32-bit words at `B` and `B + 4`), element `i` in byte `i`. -/
def vecSpec (c : Fn2) (A B ssa k0 : ℤ) : SymTerm :=
  pack4 (selC c (cell16 (.const (A + 2 * (k0 * ssa)))) (lo32 (.const B)))
    (selC c (cell16 (.const (A + 2 * ((k0 + 1) * ssa)))) (hi32 (.const B)))
    (selC c (cell16 (.const (A + 2 * ((k0 + 2) * ssa)))) (lo32 (.const (B + 4))))
    (selC c (cell16 (.const (A + 2 * ((k0 + 3) * ssa)))) (hi32 (.const (B + 4))))
/-- The spec for a tail element: the comparison `c` of the 16-bit input elements at `A` and `B`, as a
byte. -/
def tailSpec (c : Fn2) (B A : ℤ) : SymTerm := byteOf (selC c (cell16 (.const B)) (cell16 (.const A)))

/-- The empty valuation: the spec terms read only initial memory. -/
def env0 : Var → Option (Val 𝕜) := fun _ => none

theorem cell16_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (cell16 x).evalVal env M = (cell16 y).evalVal env' M := by
  simp only [cell16, SymTerm.evalVal, h]

theorem lo32_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (lo32 x).evalVal env M = (lo32 y).evalVal env' M := by
  simp only [lo32, SymTerm.evalVal, h]

theorem hi32_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm}
    (h : x.evalVal env M = y.evalVal env' M) : (hi32 x).evalVal env M = (hi32 y).evalVal env' M := by
  simp only [hi32, SymTerm.evalVal, h]

theorem const_ev (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (z : ℤ) :
    (SymTerm.const z).evalVal env M = some (.int z) := rfl

/-- A comparison's 0-or-1 value depends only on its operands' values (`c` reads no valuation). -/
theorem selC_congr {c : Fn2} (hc : fn2EnvFree c = true) {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x y x' y' : SymTerm} (hx : x.evalVal env M = x'.evalVal env' M) (hy : y.evalVal env M = y'.evalVal env' M) :
    (selC c x y).evalVal env M = (selC c x' y').evalVal env' M := by
  simp only [selC, SymTerm.evalVal, hx, hy, fn2_evalVal_congr (e₁ := env) (e₂ := env') M hc]
  rfl

theorem pack4_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s0 s1 s2 s3 t0 t1 t2 t3 : SymTerm}
    (h0 : s0.evalVal env M = t0.evalVal env' M) (h1 : s1.evalVal env M = t1.evalVal env' M)
    (h3 : s2.evalVal env M = t2.evalVal env' M) (h2 : s3.evalVal env M = t3.evalVal env' M) :
    (pack4 s0 s1 s2 s3).evalVal env M = (pack4 t0 t1 t2 t3).evalVal env' M := by
  simp only [pack4, SymTerm.evalVal, h0, h1, h3, h2]; rfl

theorem byteOf_congr {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s t : SymTerm}
    (h : s.evalVal env M = t.evalVal env' M) : (byteOf s).evalVal env M = (byteOf t).evalVal env' M := by
  simp only [byteOf, SymTerm.evalVal, h]

theorem vecVal_spec (hc : fn2EnvFree ut = true) (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) {j : ℕ} (hj : j < 2) :
    ((vecVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (vecSpec ut (SH c i).A ((SH c i).B + 16 * (SH c i).r + 8 * (j : ℤ)) ssa (8 * (SH c i).r + 4 * (j : ℤ))).evalVal env0 M₀ := by
  interval_cases j
  · simp only [vecVals, List.getD_cons_zero, vecSpec]
    apply pack4_congr <;> apply selC_congr hc
    · apply cell16_congr; rw [evalV hL M₀ c i (e71 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply lo32_congr; rw [evalV hL M₀ c i (e52 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e73 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply hi32_congr; rw [evalV hL M₀ c i (e52 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e74 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply lo32_congr; rw [evalV hL M₀ c i (e80 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e75 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply hi32_congr; rw [evalV hL M₀ c i (e80 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · simp only [vecVals, List.getD_cons_succ, List.getD_cons_zero, vecSpec]
    apply pack4_congr <;> apply selC_congr hc
    · apply cell16_congr; rw [evalV hL M₀ c i (e76 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply lo32_congr; rw [evalV hL M₀ c i (e81 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e77 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply hi32_congr; rw [evalV hL M₀ c i (e81 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e78 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply lo32_congr; rw [evalV hL M₀ c i (e83 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply cell16_congr; rw [evalV hL M₀ c i (e79 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · apply hi32_congr; rw [evalV hL M₀ c i (e83 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)

theorem tailVal_spec (hc : fn2EnvFree ut = true) (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW (SH c i)) {j : ℕ} (hj : j < 8) :
    ((tailVals ut).getD j n10).evalVal (gridEnvV L E.ntid c i) M₀ =
      (tailSpec ut ((SH c i).A + 2 * ((8 * (SH c i).r + (j : ℤ)) * ssa))
        ((SH c i).B + 16 * (SH c i).r + 2 * (j : ℤ))).evalVal env0 M₀ := by
  interval_cases j
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e71 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e52 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e126 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e127 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e131 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e80 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e135 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e136 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e140 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e81 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e144 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e146 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e150 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e83 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
  · apply byteOf_congr; apply selC_congr hc <;> apply cell16_congr
    · rw [evalV hL M₀ c i (e154 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)
    · rw [evalV hL M₀ c i (e155 hW), const_ev]; first | rfl | (congr 2; push_cast; ring_nf; done) | (congr 3; push_cast; ring_nf; done) | (congr 1; push_cast; ring_nf; done)

theorem vecW_get {s : Sh} (h : PreW s) {j : ℕ} (hj : j < 2) : ∃ sw ∈ vecW ut, sw.guard = .const 1 ∧
    sw.width = .w32 ∧ sw.addr.eval (envI s) = some (s.P + 8 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals ut).getD j n10 := by
  have hmem : (vecW ut)[j]'(by simp [vecW]; omega) ∈ vecW ut := List.getElem_mem _
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n59.eval _ = _; rw [e59 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n61.eval _ = _; rw [e61 h]; ring_nf, rfl⟩

theorem tailW_get {s : Sh} (h : PreW s) {m j : ℕ} (hj : j < m) (hj7 : j < 8) : ∃ sw ∈ (tailW ut).take m,
    sw.guard = .const 1 ∧ sw.width = .w8 ∧ sw.addr.eval (envI s) = some (s.P + 8 * s.r + (j : ℤ)) ∧
      sw.val = (tailVals ut).getD j n10 := by
  have hmem : (tailW ut)[j]'(by simp [tailW]; omega) ∈ (tailW ut).take m :=
    List.mem_take_iff_getElem.mpr ⟨j, by simp [tailW]; omega, rfl⟩
  refine ⟨_, hmem, ?_⟩
  interval_cases j
  · exact ⟨rfl, rfl, by show n56.eval _ = _; rw [e56 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n123.eval _ = _; rw [e123 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n128.eval _ = _; rw [e128 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n132.eval _ = _; rw [e132 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n137.eval _ = _; rw [e137 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n141.eval _ = _; rw [e141 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n147.eval _ = _; rw [e147 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, by show n151.eval _ = _; rw [e151 h]; ring_nf, rfl⟩

theorem width_pos (w : Width) : 0 < w.bytes := by cases w <;> simp [Width.bytes]

/-- **A bf16 or fp16 comparison kernel for every launch satisfying `Cmp16Launch`.** Thread `(c, i)`
has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row starts at byte
`P = o + q so` (1-byte bool elements), its input rows at `A = a + 2 q sa` and `B = b + 2 q sb`.

1. Full window (`t < T`, `8 r + 8 ≤ n`): output word `j < 2` at `P + 8 r + 4 j` holds the comparisons
   `c` of the first input's elements `8 r + 4 j + k` at `A + 2 (8 r + 4 j + k) ssa` with the second
   input's elements at `B + 16 r + 8 j + 2 k`, `k < 4`, element `k` in byte `k` (`vecSpec`;
   `pack4_val` gives its integer value).
2. Tail window (`t < T`, `n < 8 r + 8`): each element `8 r + j < n` ends in the byte at `P + 8 r + j`
   holding the comparison of the 16-bit input elements at `A + 2 (8 r + j) ssa` and `B + 16 r + 2 j`.
3. Every byte at least 8 bytes outside `[o, o + (T / W) so + 8 W)` is unchanged.

Assumptions: `Cmp16Launch` (launch shape, parameter values, alignment, no overflow, output apart from
the inputs); the initial memory's cells are disjoint, at most 8 bytes, and fit their width. -/
theorem cmp_b16_symbolic (hP : PathsOk bd ut) (hU : fn2EnvFree ut = true)
    (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ b w v, M₀.load b w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → 8 * (SH c i).r + 8 ≤ n →
      ∀ j : ℕ, j < 2 → ∃ v,
        g_f.global.rd ((SH c i).P + 8 * (SH c i).r + 4 * (j : ℤ)).toNat = some ⟨.w32, v⟩ ∧
        ∀ u, (vecSpec ut (SH c i).A ((SH c i).B + 16 * (SH c i).r + 8 * (j : ℤ)) ssa (8 * (SH c i).r + 4 * (j : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).t < T → n < 8 * (SH c i).r + 8 →
      ∀ j : ℕ, 8 * (SH c i).r + j < n → ∃ v,
        g_f.global.rd ((SH c i).P + 8 * (SH c i).r + (j : ℤ)).toNat = some ⟨.w8, v⟩ ∧
        ∀ u, (tailSpec ut ((SH c i).A + 2 * ((8 * (SH c i).r + (j : ℤ)) * ssa))
            ((SH c i).B + 16 * (SH c i).r + 2 * (j : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w8 u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + (T / W) * so + 8 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite 28) (fun c i => mkDec (thTbl (SH c i))) (fun c i => thRes bd (SH c i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) hP.nc
    (fun c i => regMap hL M₀ c i)
    (fun c i => mkDec_sound (thTbl_sound hL M₀ c i))
    (fun c i => (thRes_spec hP (preT hL c i)).1)
    (fun c i b w _ v hv => hfit b w v hv)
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
      sw.guard = .const 1 → sw.addr.eval (envI (SH c i)) = some z → 0 ≤ z → z % sw.width.bytes = 0 →
      sw.RunsAt (gridEnvV L E.ntid c i) M₀ z.toNat := by
    intro c i sw z hg ha hz hm
    refine ⟨by rw [hg]; rfl, by rw [evalV hL M₀ c i ha, Int.toNat_of_nonneg hz], ?_⟩
    have : ((z.toNat : ℕ) : ℤ) % (sw.width.bytes : ℤ) = 0 := by rw [Int.toNat_of_nonneg hz]; exact_mod_cast hm
    exact_mod_cast this
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    obtain ⟨sw, hm, hg, hw, ha, hv⟩ := vecW_get (ut := ut) hW hj
    have hp := ptrFacts hW; have hr := rFacts hW
    have hmem : sw ∈ thW ut (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).T = T := rfl; omega), if_pos (by have : (SH c i).n = n := rfl; omega)]
      exact hm
    obtain ⟨v, hrd, hag⟩ := cell c i sw hmem _ (runs c i sw _ hg ha (by omega) (by rw [hw]; simp only [Width.bytes]; omega))
    rw [hw] at hrd hag
    refine ⟨v, hrd, fun u hu => hag u ?_⟩
    rw [hv, vecVal_spec hU hL M₀ c i hW hj]; exact hu
  · have hW := preW hL c i ht
    have hp := ptrFacts hW; have hr := rFacts hW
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
    have hr := rFacts (preW hL c i ht)
    have hWW : (SH c i).W = W := rfl
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega


/-- **Every element of every row.** With `R` rows of `n ≤ 8 W` elements, `T = R W` working
threads and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` is in byte `k % 4` of the output word at
`o + q so + 4 (k / 4)`, the packed comparisons of the first input's elements `4 (k / 4)` to
`4 (k / 4) + 3` of row `a + 2 q sa`, element stride `ssa`, with the second input's elements from
`b + 2 q sb + 8 (k / 4)` (full window), or is the output byte `o + q so + k`, the comparison of the
16-bit input elements at `a + 2 q sa + 2 k ssa` and `b + 2 q sb + 2 k` (tail window). -/
theorem cmp_b16_every_element (hP : PathsOk bd ut) (hU : fn2EnvFree ut = true)
    (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ b w v, M₀.load b w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hn8 : n ≤ 8 * W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    (8 * (k / 8 : ℕ) + 8 ≤ n → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + 4 * ((k / 4 : ℕ) : ℤ)).toNat = some ⟨.w32, v⟩ ∧
      ∀ u, (vecSpec ut (a + 2 * ((q : ℤ) * sa)) (b + 2 * ((q : ℤ) * sb) + 8 * ((k / 4 : ℕ) : ℤ)) ssa
          (4 * ((k / 4 : ℕ) : ℤ))).evalVal env0 M₀ = some u → Val.Agree .w32 u v) ∧
    (n < 8 * (k / 8 : ℕ) + 8 → ∃ v,
      g_f.global.rd (o + (q : ℤ) * so + (k : ℤ)).toNat = some ⟨.w8, v⟩ ∧
      ∀ u, (tailSpec ut (a + 2 * ((q : ℤ) * sa) + 2 * ((k : ℤ) * ssa))
          (b + 2 * ((q : ℤ) * sb) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some u → Val.Agree .w8 u v) := by
  obtain ⟨hvec, htail, -⟩ := cmp_b16_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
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
  have hP : (SH c i).P = o + (q : ℤ) * so := by show o + (SH c i).q * so = _; rw [hsq]
  have hB : (SH c i).B = b + 2 * ((q : ℤ) * sb) := by show b + 2 * ((SH c i).q * sb) = _; rw [hsq]
  have hA : (SH c i).A = a + 2 * ((q : ℤ) * sa) := by show a + 2 * ((SH c i).q * sa) = _; rw [hsq]
  have htT : (SH c i).t < T := by rw [hst, hT]; exact htR
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨v, hrd, hag⟩ := hvec c i htT (by rw [hsr]; exact_mod_cast hn) ((k % 8) / 4) (by omega)
    have hoff : 8 * (SH c i).r + 4 * (((k % 8) / 4 : ℕ) : ℤ) = 4 * ((k / 4 : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    have hoff2 : 16 * (SH c i).r + 8 * (((k % 8) / 4 : ℕ) : ℤ) = 8 * ((k / 4 : ℕ) : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, hoff2, hoff, hB, hA] at hag
    exact ⟨v, hrd, hag⟩
  · obtain ⟨v, hrd, hag⟩ := htail c i htT (by rw [hsr]; exact_mod_cast hn) (k % 8)
      (by rw [hsr]; push_cast; omega)
    have hoff : 8 * (SH c i).r + ((k % 8 : ℕ) : ℤ) = (k : ℤ) := by
      rw [hsr]; push_cast; omega
    have hoff2 : 16 * (SH c i).r + 2 * ((k % 8 : ℕ) : ℤ) = 2 * (k : ℤ) := by
      rw [hsr]; push_cast; omega
    rw [add_assoc, hoff, hP] at hrd
    rw [add_assoc, hoff2, hoff, hB, hA] at hag
    exact ⟨v, hrd, hag⟩

/-! ## The stored values as integers -/

/-- A comparison's 0-or-1 value: 1 where `c` gives 1, 0 where it gives another value. -/
theorem selC_val {c : Fn2} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm} {u : Val 𝕜}
    (h : (SymTerm.app2 c x y).evalVal env M = some u) :
    (selC c x y).evalVal env M = some (.int (if u = .int 1 then 1 else 0)) := by
  unfold selC
  rw [show (SymTerm.app3 .selp (.app2 c x y) n10 n20).evalVal env M =
      ((SymTerm.app2 c x y).evalVal env M).bind (fun d => if d = .int 1 then (n10 : SymTerm).evalVal env M
        else (n20 : SymTerm).evalVal env M) from rfl, h, Option.bind_some]
  split_ifs <;> rfl

/-- Four 0-or-1 results packed by the kernel's two byte permutes: result `j` in byte `j`. -/
theorem pack4_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s0 s1 s2 s3 : SymTerm} {a0 b1 b2 b3 : Bool}
    (h0 : s0.evalVal env M = some (.int (if a0 then 1 else 0)))
    (h1 : s1.evalVal env M = some (.int (if b1 then 1 else 0)))
    (h3 : s2.evalVal env M = some (.int (if b2 then 1 else 0)))
    (h2 : s3.evalVal env M = some (.int (if b3 then 1 else 0))) :
    (pack4 s0 s1 s2 s3).evalVal env M = some (.int ((if a0 then 1 else 0) + 256 * (if b1 then 1 else 0) +
      65536 * (if b2 then 1 else 0) + 16777216 * (if b3 then 1 else 0))) := by
  simp only [pack4, SymTerm.evalVal, h0, h1, h3, h2, n165, n177]
  cases a0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- A 0-or-1 result as the byte the tail stores. -/
theorem byte_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s : SymTerm} {a : Bool}
    (h : s.evalVal env M = some (.int (if a then 1 else 0))) :
    (byteOf s).evalVal env M = some (.int (if a then 1 else 0)) := by
  rw [show (byteOf s).evalVal env M = (s.evalVal env M).bind (fun d => Fn1.evalVal M (Fn1.cvtData none
      { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false Width.w8)
      (CTy.int false Width.w16) Width.w8 Width.w16) d) from rfl, h]
  cases a <;> rfl

end
end Sol.Cmp16Nx

#print axioms Sol.Cmp16Nx.cmp_b16_symbolic
#print axioms Sol.Cmp16Nx.cmp_b16_every_element
#print axioms Sol.Cmp16Nx.pack4_val
#print axioms Sol.Cmp16Nx.byte_val
