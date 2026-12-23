import Sol.V1HTSound
import Sol.F32TTheorem
import Sol.AddSymTheorem

/-!
# The vector-width-1 16-bit three-input kernels are correct for every shape

`v1t_b16_symbolic` and `v1t_b16_every_element`: for any grid size, row count, row length, window count,
pointers and row strides that satisfy `V1HTLaunch`, every finished run of a kernel whose paths match
the records (`PathsOk bd u`) leaves each output element equal to `u` of the matching input elements,
and memory away from the output unchanged. This is the kernel the builder launches when the row has
one element; the theorem covers any row length up to the window count.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1HT
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT qW cell16 envI paramOk width_pos env0 const_ev cell16_congr)
open Sol.F32 (mkDec mkDec_sound checkRun of_checkRun t_eq)
open Sol.F32T (Sh3 Sh3.abH Sh3.acH Sh3.CH envIT TCongr)
open Sol.V1H (PreW rFacts)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {bd : Stmt} {u : SymTerm → SymTerm → SymTerm → SymTerm}

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem launchFits (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) : E.LaunchFits block L := by
  have := hL.G1; have := hL.aEnd; have := hL.bEnd; have := hL.eEnd; have := hL.oEnd
  have := hL.a0; have := hL.b0; have := hL.e0; have := hL.o0; have := hL.T0; have := hL.T1; have := hL.W1; have := hL.W2
  have := hL.n0; have := hL.n1; have := hL.p440; have := hL.p441
  have := hL.sa0; have := hL.sb0; have := hL.se0; have := hL.so0; have := hL.sa1; have := hL.sb1; have := hL.se1
  have := hL.so1
  have hab : 0 ≤ 2 * ((T / W) * sa) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hbb : 0 ≤ 2 * ((T / W) * sb) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hee : 0 ≤ 2 * ((T / W) * se) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  have hoo : 0 ≤ 2 * ((T / W) * so) := by
    have := Int.ediv_nonneg hL.T0 (by omega : (0 : ℤ) ≤ W); positivity
  refine ⟨hL.ntid, rfl, by rw [hL.nctaid]; simp; omega, by rw [hL.nctaid]; simp, by rw [hL.nctaid]; simp,
    fun p hp => Or.inl ?_⟩
  simp only [E, ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paramOk hL.pa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pe (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.po (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pn (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pW (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pT (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.p6 (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psa (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.psb (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pse (by omega) (by simp only [Width.bits]; omega)
  · exact paramOk hL.pso (by omega) (by simp only [Width.bits]; omega)

theorem thW_width {s : Sh3} {sw : SymGlobalWrite} (h : sw ∈ thW u s) : sw.width.bytes ≤ 4 := by
  unfold thW at h
  split_ifs at h
  · cases h
  · cases h
  · simp only [workW, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp [Width.bytes]

local notation "SH" c:max i:max => (shape a b e o n W T sa sb se so c i)

/-- A work thread's row quantities are within the launch-wide bounds. -/
theorem rowBounds (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).abH.t < T) :
    (SH c i).abH.q * so ≤ (T / W) * so ∧ (SH c i).abH.q * sa ≤ (T / W) * sa ∧ (SH c i).abH.q * sb ≤ (T / W) * sb ∧
      (SH c i).abH.q * se ≤ (T / W) * se ∧
      0 ≤ (SH c i).abH.q * so ∧ 0 ≤ (SH c i).abH.q * sa ∧ 0 ≤ (SH c i).abH.q * sb ∧ 0 ≤ (SH c i).abH.q * se := by
  have hq := qW (preT hL c i)
  have hqle : (SH c i).abH.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨Int.mul_le_mul_of_nonneg_right hqle hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sb0, Int.mul_le_mul_of_nonneg_right hqle hL.se0,
    Int.mul_nonneg hq.1 hL.so0, Int.mul_nonneg hq.1 hL.sa0, Int.mul_nonneg hq.1 hL.sb0, Int.mul_nonneg hq.1 hL.se0⟩

theorem hrsiAll (hP : PathsOk bd u) (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) (hle8 : M₀.CellsLe8) :
    GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (thRes bd (SH c i)).reads) := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hR
  dsimp only at hsw hR
  rw [(thRes_spec hP (SH c₁ i₁)).2.1] at hsw
  obtain ⟨ht₁, l₁, wb, u₁, rW₁⟩ := write_range hL M₀ c₁ i₁ hsw hrun
  have rb₁ := rowBounds hL c₁ i₁ ht₁
  have hr₁ := rFacts (preW hL c₁ i₁ ht₁).1
  obtain ⟨sr, hsr, _, hra, hrw, _⟩ := hR
  rw [(thRes_spec hP (SH c₂ i₂)).2.2.1] at hsr
  -- the read lies in a row of `a`, `b` or `e`
  have hin : ∃ x, sr.addr.eval (envIT (SH c₂ i₂)) = some x ∧ InRows (SH c₂ i₂) x sr.width ∧
      (SH c₂ i₂).abH.t < T := by
    unfold thR at hsr
    split_ifs at hsr with h1 h2
    · cases hsr
    · cases hsr
    · have hW := preW hL c₂ i₂ (by have : (SH c₂ i₂).abH.T = T := rfl; omega)
      obtain ⟨_, x, hx, hi⟩ := workR_mem hW hsr
      exact ⟨x, hx, hi, by have : (SH c₂ i₂).abH.T = T := rfl; omega⟩
  obtain ⟨x, hx, hi, ht₂⟩ := hin
  rw [evalV hL M₀ c₂ i₂ hx, Option.some.injEq, Val.int.injEq] at hra
  subst hrw
  have rb₂ := rowBounds hL c₂ i₂ ht₂
  have hr₂ := rFacts (preW hL c₂ i₂ ht₂).1
  have hA : (SH c₂ i₂).abH.A = a + 2 * ((SH c₂ i₂).abH.q * sa) := rfl
  have hB : (SH c₂ i₂).abH.B = b + 2 * ((SH c₂ i₂).abH.q * sb) := rfl
  have hC : (SH c₂ i₂).CH = e + 2 * ((SH c₂ i₂).abH.q * se) := rfl
  have hWW : (SH c₂ i₂).abH.W = W := rfl
  have hW1 : (SH c₁ i₁).abH.W = W := rfl
  have hsepA := hL.sepA; have hsepB := hL.sepB; have hsepE := hL.sepE
  unfold InRows at hi
  rw [hA, hB, hC] at hi
  have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + sw.width.bytes + 8 ≤ a_r) := by
    rcases hi with hi | hi | hi <;> omega
  refine ⟨by omega, fun y cl hy hov => ?_⟩
  have h8 := hle8 y cl hy
  rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
  omega

theorem honeAll (hP : PathsOk bd u) (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (thRes bd (SH c i)).writes) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
  dsimp only at h₁ h₂
  rw [(thRes_spec hP (SH c₁ i₁)).2.1] at h₁
  rw [(thRes_spec hP (SH c₂ i₂)).2.1] at h₂
  obtain ⟨_, _, h, hw, _⟩ := write_overlap hL M₀ c₁ i₁ h₁ hr₁ c₂ i₂ h₂ hr₂ hov
  exact ⟨h, hw⟩

/-- The spec for an output element: `u` of the 16-bit input elements at byte addresses `A` (of `a`),
`B` (of `b`) and `C` (of `e`). -/
def spec (u : SymTerm → SymTerm → SymTerm → SymTerm) (A B C : ℤ) : SymTerm :=
  u (cell16 (.const A)) (cell16 (.const B)) (cell16 (.const C))

theorem val_spec (hu : TCongr 𝕜 u) (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hW : PreW3 (SH c i)) :
    (val u).evalVal (gridEnvV L E.ntid c i) M₀ =
      (spec u ((SH c i).abH.A + 2 * (SH c i).abH.r) ((SH c i).abH.B + 2 * (SH c i).abH.r)
        ((SH c i).CH + 2 * (SH c i).abH.r)).evalVal env0 M₀ := by
  apply hu <;> apply cell16_congr
  · rw [evalV hL M₀ c i (e41 hW.1), const_ev]
  · rw [evalV hL M₀ c i (e48 hW.1), const_ev]
  · rw [evalV hL M₀ c i (e55 hW.2), const_ev]

/-- **A vector-width-1 16-bit three-input kernel for every launch satisfying `V1HTLaunch`.** Thread
`(c, i)` has global index `t = 256 c + i`, row `q = t / W` and window `r = t % W`; its output row
starts at byte `P = o + 2 q so`, its input rows at `A = a + 2 q sa`, `B = b + 2 q sb` and `C = e + 2 q se`.

1. If `t < T` and `r < n`, the 16-bit cell `P + 2 r` ends holding `u` of the input elements at
   `A + 2 r`, `B + 2 r` and `C + 2 r`.
2. Every byte at least 8 bytes outside `[o, o + 2 (T / W) so + 2 W)` is unchanged.

Assumptions: `V1HTLaunch` (launch shape, parameter values, the output aligned to its elements, no
overflow, output apart from the inputs); the initial memory's cells are disjoint, at most 8 bytes,
and fit their width. -/
theorem v1t_b16_symbolic (hP : PathsOk bd u) (hU : TCongr 𝕜 u)
    (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid), (SH c i).abH.t < T → (SH c i).abH.r < n → ∃ v,
        g_f.global.rd ((SH c i).abH.P + 2 * (SH c i).abH.r).toNat = some ⟨.w16, v⟩ ∧
        ∀ w, (spec u ((SH c i).abH.A + 2 * (SH c i).abH.r) ((SH c i).abH.B + 2 * (SH c i).abH.r)
          ((SH c i).CH + 2 * (SH c i).abH.r)).evalVal env0 M₀ = some w →
          Val.Agree .w16 w v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have main := Sol.pathExec_grid_finalMem (block := block) (ps := ps) (body := bd)
    (fun _ _ => nzRewrite 36) (fun c i => mkDec (thTbl (SH c i))) (fun c i => thRes bd (SH c i))
    hpsE (launchFits hL) hL.cluster
    (by decide) (by decide) (by decide) (by decide) hP.nc
    (fun c i => regMap hL M₀ c i)
    (fun c i => mkDec_sound (thTbl_sound hL M₀ c i))
    (fun c i => (thRes_spec hP (SH c i)).1)
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i bb hb => by rw [(thRes_spec hP (SH c i)).2.2.2.1] at hb; cases hb)
    (fun c i g hg => by rw [(thRes_spec hP (SH c i)).2.2.2.2] at hg; cases hg)
    regs hdisj hle8 (hrsiAll hP hL M₀ hle8) (honeAll hP hL M₀)
    (fun c i sw hsw => by
      rw [(thRes_spec hP (SH c i)).2.1] at hsw
      have := thW_width hsw; omega)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  have cell : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite), sw ∈ thW u (SH c i) →
      ∀ x : ℕ, sw.RunsAt (gridEnvV L E.ntid c i) M₀ x → ∃ v, g_f.global.rd x = some ⟨sw.width, v⟩ ∧
        ∀ w, sw.val.evalVal (gridEnvV L E.ntid c i) M₀ = some w → Val.Agree sw.width w v := by
    intro c i sw hsw x hx
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ :=
      hvals c i sw x (by show sw ∈ (thRes bd (SH c i)).writes; rw [(thRes_spec hP (SH c i)).2.1]; exact hsw) hx
    have hsw'' : sw' ∈ thW u (SH c' i') := by
      have := hsw'; rwa [(thRes_spec hP (SH c' i')).2.1] at this
    have hp := width_pos sw'.width
    have hp' := width_pos sw.width
    obtain ⟨rfl, rfl, -, -, hv⟩ := write_overlap hL M₀ c i hsw hx c' i' hsw'' hr' ⟨by omega, by omega⟩
    exact ⟨v, hrd, fun w hw => by exact hag w (by rw [← hv]; exact hw)⟩
  refine ⟨fun c i ht hn => ?_, fun x hx => hframe x ?_⟩
  · have hW := preW hL c i ht
    have hr := rFacts hW.1
    have hP0 : 0 ≤ (SH c i).abH.P := by
      have := (rowBounds hL c i ht).2.2.2.2.1; have := hL.o0; show 0 ≤ o + 2 * ((SH c i).abH.q * so); omega
    have hmem : workW u ⊆ thW u (SH c i) := by
      unfold thW; rw [if_neg (by have : (SH c i).abH.T = T := rfl; omega), if_neg (by have : (SH c i).abH.n = n := rfl; omega)]
    have hsw : (⟨n10, n34, Width.w16, val u⟩ : SymGlobalWrite) ∈ thW u (SH c i) :=
      hmem (List.mem_singleton.mpr rfl)
    have hruns : (⟨n10, n34, Width.w16, val u⟩ : SymGlobalWrite).RunsAt (gridEnvV L E.ntid c i) M₀
        ((SH c i).abH.P + 2 * (SH c i).abH.r).toNat := by
      refine ⟨rfl, by rw [evalV hL M₀ c i (e34 hW.1), Int.toNat_of_nonneg (by omega)], ?_⟩
      have hmod : ((SH c i).abH.P + 2 * (SH c i).abH.r) % 2 = 0 := by
        have := hL.o2; show (o + 2 * ((SH c i).abH.q * so) + 2 * (SH c i).abH.r) % 2 = 0; omega
      have : ((((SH c i).abH.P + 2 * (SH c i).abH.r).toNat : ℕ) : ℤ) % ((Width.w16.bytes : ℕ) : ℤ) = 0 := by
        rw [Int.toNat_of_nonneg (by omega)]; simpa [Width.bytes] using hmod
      exact_mod_cast this
    obtain ⟨v, hrd, hag⟩ := cell c i _ hsw _ hruns
    refine ⟨v, hrd, fun w hw => hag w ?_⟩
    show (val u).evalVal _ _ = _
    rw [val_spec hU hL M₀ c i hW]; exact hw
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [(thRes_spec hP (SH c i)).2.1] at hsw
    obtain ⟨ht, l, wb, ub, rW⟩ := write_range hL M₀ c i hsw hry
    have rb := rowBounds hL c i ht
    have hWW : (SH c i).abH.W = W := rfl
    have hr := rFacts (preW hL c i ht).1
    have key : (y : ℤ) + sw.width.bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by rw [wb]; omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

/-- **Every element of every row.** With `R` rows of `n ≤ W` elements, `T = R W` working threads
and enough CTAs (`R W ≤ 256 G`), element `k` of row `q` ends in the 16-bit output cell
`o + 2 q so + 2 k`, equal to `u` of the input elements at the same offsets. -/
theorem v1t_b16_every_element (hP : PathsOk bd u) (hU : TCongr 𝕜 u)
    (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init bd L regs M₀) g_f)
    (hfin : g_f.Finished) (R : ℕ) (hT : T = R * W) (hnW : n ≤ W) (hG : R * W ≤ 256 * G)
    (q k : ℕ) (hq : q < R) (hk : k < n) :
    ∃ v, g_f.global.rd (o + 2 * ((q : ℤ) * so) + 2 * (k : ℤ)).toNat = some ⟨.w16, v⟩ ∧
      ∀ w, (spec u (a + 2 * ((q : ℤ) * sa) + 2 * (k : ℤ)) (b + 2 * ((q : ℤ) * sb) + 2 * (k : ℤ))
          (e + 2 * ((q : ℤ) * se) + 2 * (k : ℤ))).evalVal
          env0 M₀ = some w → Val.Agree .w16 w v := by
  obtain ⟨hcell, -⟩ := v1t_b16_symbolic hP hU hL M₀ hdisj hle8 hfit regs hrun hfin
  have hW1 := hL.W1
  have hkW : (k : ℤ) < W := by omega
  set t : ℕ := q * W.toNat + k with ht
  have htW : (t : ℤ) = q * W + k := by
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
  have hst : (SH c i).abH.t = t := by
    show 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t; push_cast; omega
  have hsq : (SH c i).abH.q = q := by
    show (SH c i).abH.t / W = q
    rw [hst, htW, add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) hkW,
      zero_add]
  have hsr : (SH c i).abH.r = k := by
    show (SH c i).abH.t % W = _
    rw [hst, htW, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hkW]
  have hP' : (SH c i).abH.P = o + 2 * ((q : ℤ) * so) := by show o + 2 * ((SH c i).abH.q * so) = _; rw [hsq]
  have hA : (SH c i).abH.A = a + 2 * ((q : ℤ) * sa) := by show a + 2 * ((SH c i).abH.q * sa) = _; rw [hsq]
  have hB : (SH c i).abH.B = b + 2 * ((q : ℤ) * sb) := by show b + 2 * ((SH c i).abH.q * sb) = _; rw [hsq]
  have hC : (SH c i).CH = e + 2 * ((q : ℤ) * se) := by show e + 2 * ((SH c i).abH.q * se) = _; rw [hsq]
  have htT : (SH c i).abH.t < T := by rw [hst, hT]; exact htR
  obtain ⟨v, hrd, hag⟩ := hcell c i htT (by rw [hsr]; exact_mod_cast hk)
  rw [hP', hsr] at hrd
  rw [hA, hB, hC, hsr] at hag
  exact ⟨v, hrd, hag⟩

end
end Sol.V1HT

#print axioms Sol.V1HT.v1t_b16_symbolic
#print axioms Sol.V1HT.v1t_b16_every_element
