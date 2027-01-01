import Sol.PathGrid
import Sol.PathCheck
import Sol.NodeEval
import Sol.WarpEnv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# From each thread's run to the grid's final memory, for the elementwise kernels

Every elementwise template has the same last step. Each thread writes one run of adjacent cells (`IsRun`),
the runs of two threads don't meet, and every read stays 8 bytes away from the output region. Then
each cell a thread writes holds that thread's value at the end, and memory away from the output
region is unchanged (`grid_cells`).

`window_cells` specializes it to thread `t` handling window `t % W` of row `t / W`, and
`thread_of_element` finds the thread for an element.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol
open Sol.AddConc IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `W` writes adjacent `w`-wide cells from byte `base` on, unconditionally. -/
def IsRun (env : Var → Option ℤ) (W : List SymGlobalWrite) (base : ℤ) (w : Width) : Prop :=
  ∀ (j : ℕ) (hj : j < W.length), W[j].guard = .const 1 ∧ W[j].width = w ∧
    W[j].addr.eval env = some (base + w.bytes * (j : ℤ))

theorem IsRun.take {env : Var → Option ℤ} {W : List SymGlobalWrite} {base : ℤ} {w : Width}
    (h : IsRun env W base w) (m : ℕ) : IsRun env (W.take m) base w := fun j hj => by
  simp only [List.length_take] at hj
  simpa using h j (by omega)

theorem width_pos (w : Width) : 0 < w.bytes := by cases w <;> simp [Width.bytes]

theorem mkDec_sound {tbl : List (SymTerm × Bool)} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (htbl : ∀ p ∈ tbl, p.1.evalVal env M₀ = some (.int (if p.2 then 1 else 0))) :
    ∀ g b, mkDec tbl g = some b → g.evalVal env M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold mkDec at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have he := List.find?_some hp
  rw [← eq_of_teq he]
  exact htbl p hm

/-- **The grid's final memory from each thread's run.** Thread `(c, i)`'s branch decisions are `tbl c i`,
and the executor's run with them gives writes `W c i`, reads `R c i`, vector-store bases `B c i` and
leftover guards `G c i`. If the writes are runs of cells that don't meet across threads and lie in
`[outLo, outHi)`, and the reads stay 8 bytes away from there, then every written cell ends with its
thread's value, and every byte at least 8 bytes outside `[outLo, outHi)` is unchanged. -/
theorem grid_cells
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜} {body : Stmt}
    {rm : SymTerm → SymTerm} {envI : Fin L.nctaid.size → Fin E.ntid → Var → Option ℤ}
    {tbl : Fin L.nctaid.size → Fin E.ntid → List (SymTerm × Bool)}
    {W : Fin L.nctaid.size → Fin E.ntid → List SymGlobalWrite}
    {R : Fin L.nctaid.size → Fin E.ntid → List SymGlobalRead}
    {B : Fin L.nctaid.size → Fin E.ntid → List SymStvBase}
    {G : Fin L.nctaid.size → Fin E.ntid → List SymTerm}
    {base : Fin L.nctaid.size → Fin E.ntid → ℤ} {w : Fin L.nctaid.size → Fin E.ntid → Width}
    {outLo outHi : ℤ}
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hblock : block.x < 2 ^ 32 ∧ block.y < 2 ^ 32 ∧ block.z < 2 ^ 32 ∧ block.size < 2 ^ 32)
    (hnc : stmtIsNoCollAsync body = true)
    (henv : ∀ c i v z, envI c i v = some z → gridEnvV L E.ntid c i v = some (.int z))
    (hcell : ∀ c i a w z, envI c i (.initCell a w) = some z → False)
    (hrm : ∀ c i, RegMapSound rm (gridEnvV L E.ntid c i) M₀)
    (hrun : ∀ c i, checkRun (pathExec block ps rm (mkDec (tbl c i)) initPureRegs0 body)
      (W c i) (R c i) (B c i) (G c i) = true)
    (htbl : ∀ c i, ∀ p ∈ tbl c i, p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)))
    (hG : ∀ c i, ∀ g ∈ G c i, ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (hW : ∀ c i, IsRun (envI c i) (W c i) (base c i) (w c i))
    (hout : ∀ c i, W c i ≠ [] → outLo ≤ base c i ∧ base c i + (w c i).bytes * (W c i).length ≤ outHi ∧
      0 ≤ base c i ∧ base c i % (w c i).bytes = 0)
    (hapart : ∀ c i c' i', W c i ≠ [] → W c' i' ≠ [] → ¬ (c = c' ∧ i = i') →
      base c i + (w c i).bytes * (W c i).length ≤ base c' i' ∨
        base c' i' + (w c' i').bytes * (W c' i').length ≤ base c i)
    (hR : ∀ c i, ∀ rd ∈ R c i, ∃ x, rd.addr.eval (envI c i) = some x ∧
      (x + rd.width.bytes + 8 ≤ outLo ∨ outHi + 8 ≤ x))
    (hB : ∀ c i, ∀ bb ∈ B c i, ∃ x, bb.addr.eval (envI c i) = some x ∧ x + bb.len * bb.width.bytes < 2 ^ 64)
    (hw8 : ∀ c i, (w c i).bytes ≤ 8) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (j : ℕ) (hj : j < (W c i).length), ∃ v,
      g_f.global.rd (base c i + (w c i).bytes * (j : ℤ)).toNat = some ⟨w c i, v⟩ ∧
      ∀ u, (W c i)[j].val.evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree (w c i) u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ outLo ∨ outHi + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have ev : ∀ c i {x : SymTerm} {z : ℤ}, x.eval (envI c i) = some z →
      x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) := fun c i x z h =>
    SymTerm.evalVal_of_eval M₀ (henv c i) (fun a w z h => (hcell c i a w z h).elim) x h
  choose res hres hw hr hb hg using fun c i => of_checkRun (hrun c i)
  -- where a write runs: cell `j` of its thread's run
  have at_ : ∀ {c i} {sw : SymGlobalWrite} {x : ℕ}, sw ∈ W c i → sw.RunsAt (gridEnvV L E.ntid c i) M₀ x →
      sw.width = w c i ∧ ∃ j, ∃ hj : j < (W c i).length,
        (x : ℤ) = base c i + (w c i).bytes * (j : ℤ) ∧ sw.val = (W c i)[j].val := by
    intro c i sw x hsw hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsw
    obtain ⟨_, h1, h2⟩ := hW c i j hj
    have h4 := hx.2.1
    rw [ev c i h2, Option.some.injEq, Val.int.injEq] at h4
    exact ⟨h1, j, hj, h4.symm, rfl⟩
  have inside : ∀ {c i} {j : ℕ}, j < (W c i).length → W c i ≠ [] ∧
      ((w c i).bytes : ℤ) * j + (w c i).bytes ≤ (w c i).bytes * (W c i).length ∧ (0 : ℤ) ≤ (w c i).bytes * j := by
    intro c i j hj
    refine ⟨fun h => by simp [h] at hj, ?_, by positivity⟩
    have : ((j : ℤ) + 1) ≤ (W c i).length := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ (w c i).bytes by positivity)
    linarith
  -- two writes that overlap are the same cell of the same thread
  have one : ∀ {c₁ i₁ c₂ i₂} {sw₁ sw₂ : SymGlobalWrite} {x₁ x₂ : ℕ}, sw₁ ∈ W c₁ i₁ → sw₂ ∈ W c₂ i₂ →
      sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁ → sw₂.RunsAt (gridEnvV L E.ntid c₂ i₂) M₀ x₂ →
      x₁ < x₂ + sw₂.width.bytes → x₂ < x₁ + sw₁.width.bytes →
      c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ sw₁.width = sw₂.width ∧ sw₁.val = sw₂.val := by
    intro c₁ i₁ c₂ i₂ sw₁ sw₂ x₁ x₂ h₁ h₂ r₁ r₂ o₁ o₂
    obtain ⟨w₁, j₁, hj₁, e₁, v₁⟩ := at_ h₁ r₁
    obtain ⟨w₂, j₂, hj₂, e₂, v₂⟩ := at_ h₂ r₂
    rw [w₂] at o₁; rw [w₁] at o₂
    obtain ⟨n₁, a₁, b₁⟩ := inside hj₁
    obtain ⟨n₂, a₂, b₂⟩ := inside hj₂
    by_cases hci : c₁ = c₂ ∧ i₁ = i₂
    · obtain ⟨rfl, rfl⟩ := hci
      have hpos : (0 : ℤ) < (w c₁ i₁).bytes := by exact_mod_cast width_pos _
      have hj : j₁ = j₂ := by
        have h1 : ((w c₁ i₁).bytes : ℤ) * j₁ < (w c₁ i₁).bytes * (j₂ + 1) := by rw [mul_add, mul_one]; omega
        have h2 : ((w c₁ i₁).bytes : ℤ) * j₂ < (w c₁ i₁).bytes * (j₁ + 1) := by rw [mul_add, mul_one]; omega
        have h3 := lt_of_mul_lt_mul_left h1 hpos.le
        have h4 := lt_of_mul_lt_mul_left h2 hpos.le
        omega
      subst hj
      exact ⟨rfl, rfl, by omega, by rw [w₁, w₂], by rw [v₁, v₂]⟩
    · exact absurd (hapart c₁ i₁ c₂ i₂ n₁ n₂ hci) (by omega)
  obtain ⟨_, hvals, hframe⟩ := pathExec_grid_finalMem (block := block) (ps := ps) (body := body)
    (fun _ _ => rm) (fun c i => mkDec (tbl c i)) res hps hL hcluster hblock.1 hblock.2.1 hblock.2.2.1 hblock.2.2.2
    hnc hrm (fun c i => mkDec_sound (htbl c i)) hres
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i bb hbb p hp _ j hj => by
      rw [hb] at hbb
      obtain ⟨x, hx, hlt⟩ := hB c i bb hbb
      rw [ev c i hx, Option.some.injEq, Val.int.injEq] at hp
      have : (j : ℤ) * bb.width.bytes ≤ bb.len * bb.width.bytes :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
      have : (p : ℤ) + j * bb.width.bytes < 2 ^ 64 := by omega
      exact_mod_cast this)
    (fun c i g hgg => by rw [hg] at hgg; exact hG c i g hgg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hRd
      dsimp only at hsw hRd
      rw [hw] at hsw
      obtain ⟨hww, j, hj, hx, _⟩ := at_ hsw hrw
      obtain ⟨hn, ha, hb0⟩ := inside hj
      have ho := hout c₁ i₁ hn
      obtain ⟨sr, hsr, _, hra, hrw', _⟩ := hRd
      rw [hr] at hsr
      obtain ⟨x, hx', hfar⟩ := hR c₂ i₂ sr hsr
      rw [ev c₂ i₂ hx', Option.some.injEq, Val.int.injEq] at hra
      subst hrw'
      rw [hww]
      have key : ((a_r : ℤ) + sr.width.bytes + 8 ≤ a_w) ∨ ((a_w : ℤ) + (w c₁ i₁).bytes + 8 ≤ a_r) := by omega
      refine ⟨by omega, fun y cl hy hov => ?_⟩
      have h8 := hle8 y cl hy
      rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
      omega)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      dsimp only at h₁ h₂
      rw [hw] at h₁ h₂
      obtain ⟨_, _, h, hw, _⟩ := one h₁ h₂ hr₁ hr₂ hov.1 hov.2
      exact ⟨h, hw⟩)
    (fun c i sw hsw => by
      rw [hw] at hsw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsw
      rw [(hW c i j hj).2.1]; exact hw8 c i)
    hsteps hfin
  refine ⟨fun c i j hj => ?_, fun x hx => hframe x ?_⟩
  · obtain ⟨hn, ha, hb0⟩ := inside hj
    obtain ⟨_, _, h0, hal⟩ := hout c i hn
    obtain ⟨hg1, hwd, had⟩ := hW c i j hj
    have hmem : (W c i)[j] ∈ (res c i).writes := by rw [hw]; exact List.getElem_mem _
    have hz : 0 ≤ base c i + (w c i).bytes * (j : ℤ) := by omega
    have hruns : (W c i)[j].RunsAt (gridEnvV L E.ntid c i) M₀ (base c i + (w c i).bytes * (j : ℤ)).toNat := by
      refine ⟨by rw [hg1]; rfl, by rw [ev c i had, Int.toNat_of_nonneg hz], ?_⟩
      rw [hwd]
      have : (((base c i + (w c i).bytes * (j : ℤ)).toNat : ℕ) : ℤ) % ((w c i).bytes : ℤ) = 0 := by
        rw [Int.toNat_of_nonneg hz, Int.add_mul_emod_self_left]; exact hal
      exact_mod_cast this
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals c i _ _ hmem hruns
    rw [hw] at hsw'
    have hp := width_pos sw'.width
    have hp' := width_pos (W c i)[j].width
    obtain ⟨rfl, rfl, -, -, hv⟩ := one (List.getElem_mem hj) hsw' hruns hr' (by omega) (by omega)
    rw [hwd] at hrd hag
    exact ⟨v, hrd, fun u hu => hag u (by rw [← hv]; exact hu)⟩
  · intro c i sw y hsw hry
    dsimp only at hsw
    rw [hw] at hsw
    obtain ⟨hww, j, hj, hy, _⟩ := at_ hsw hry
    obtain ⟨hn, ha, hb0⟩ := inside hj
    have ho := hout c i hn
    rw [hww]
    have key : (y : ℤ) + (w c i).bytes + 8 ≤ x ∨ (x : ℤ) + 8 ≤ y := by omega
    refine ⟨by omega, by omega, fun z cl hz hov => ?_⟩
    have h8 := hle8 z cl hz
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

/-! ## Rows and windows -/

/-- Rows of `N` bytes at stride `e * so` don't meet, when a row fits its stride or there is one row. -/
theorem rows_apart {o so e N T W t t' : ℤ} (hW : 1 ≤ W) (hso : 0 ≤ so) (he : 0 ≤ e)
    (h0 : 0 ≤ t) (h0' : 0 ≤ t') (ht : t < T) (ht' : t' < T) (hrows : N ≤ e * so ∨ T ≤ W) (hne : t / W ≠ t' / W) :
    o + e * (t / W * so) + N ≤ o + e * (t' / W * so) ∨ o + e * (t' / W * so) + N ≤ o + e * (t / W * so) := by
  rcases hrows with h | h
  · have step : ∀ {q q' : ℤ}, q < q' → o + e * (q * so) + N ≤ o + e * (q' * so) := by
      intro q q' hq
      have := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ q' by omega) hso) he
      rw [add_mul, one_mul, mul_add] at this
      linarith
    exact (lt_or_gt_of_ne hne).imp step step
  · exact absurd ((Int.ediv_eq_zero_of_lt h0 (by omega)).trans (Int.ediv_eq_zero_of_lt h0' (by omega)).symm) hne

/-- Two threads' windows don't meet: thread `t` writes at most `w` bytes from `P + w (t % W)` on, inside
the `N` bytes of its row, which starts at `P`. -/
theorem windows_apart {W w N t t' P P' l l' : ℤ} (hW : 1 ≤ W) (hw : 0 ≤ w) (hne : t ≠ t')
    (hsame : t / W = t' / W → P = P') (hrow : t / W ≠ t' / W → P + N ≤ P' ∨ P' + N ≤ P)
    (hl : l ≤ w) (hl' : l' ≤ w) (hN : w * (t % W) + l ≤ N) (hN' : w * (t' % W) + l' ≤ N) :
    P + w * (t % W) + l ≤ P' + w * (t' % W) ∨ P' + w * (t' % W) + l' ≤ P + w * (t % W) := by
  have hr : 0 ≤ t % W := Int.emod_nonneg _ (by omega)
  have hr' : 0 ≤ t' % W := Int.emod_nonneg _ (by omega)
  have p1 := mul_nonneg hw hr
  have p2 := mul_nonneg hw hr'
  by_cases hq : t / W = t' / W
  · obtain rfl := hsame hq
    have hrr : t % W ≠ t' % W := fun h => hne (by rw [← Int.mul_ediv_add_emod t W, ← Int.mul_ediv_add_emod t' W, hq, h])
    rcases lt_or_gt_of_ne hrr with h | h
    · have := mul_le_mul_of_nonneg_left (show t % W + 1 ≤ t' % W by omega) hw
      rw [mul_add, mul_one] at this; exact Or.inl (by linarith)
    · have := mul_le_mul_of_nonneg_left (show t' % W + 1 ≤ t % W by omega) hw
      rw [mul_add, mul_one] at this; exact Or.inr (by linarith)
  · rcases hrow hq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Element `k` of row `q` belongs to thread `t = q W + k / K` (CTA `t / 256`, thread `t % 256`), when
the grid has a thread for every window. -/
theorem thread_of_element {G R : ℕ} {W n : ℤ} {K q k : ℕ} (hW : 1 ≤ W) (hK : 0 < K) (hn : n ≤ K * W)
    (hG : (R : ℤ) * W ≤ 256 * G) (hq : q < R) (hk : (k : ℤ) < n) :
    ∃ c i : ℕ, c < G ∧ i < 256 ∧ 256 * (c : ℤ) + i < R * W ∧ (256 * (c : ℤ) + i) / W = q ∧
      (256 * (c : ℤ) + i) % W = (k / K : ℕ) := by
  have hkW : ((k / K : ℕ) : ℤ) < W := by
    have h1 : (k : ℤ) < K * W := by omega
    have h2 : (K * (k / K) : ℕ) ≤ k := Nat.mul_div_le k K
    have h3 : (K : ℤ) * (k / K : ℕ) < K * W := lt_of_le_of_lt (by exact_mod_cast h2) h1
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  set t : ℕ := q * W.toNat + k / K with ht
  have htW : (t : ℤ) = (k / K : ℕ) + q * W := by
    rw [ht]; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  have htR : (t : ℤ) < R * W := by
    have : ((q : ℤ) + 1) * W ≤ R * W := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [add_mul, one_mul] at this; omega
  have hst : 256 * ((t / 256 : ℕ) : ℤ) + ((t % 256 : ℕ) : ℤ) = t := by push_cast; omega
  refine ⟨t / 256, t % 256, by omega, by omega, by rw [hst]; exact htR, ?_, ?_⟩
  · rw [hst, htW, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hkW, zero_add]
  · rw [hst, htW, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hkW]

/-- A launch parameter that holds an integer fitting its width, as `LaunchFits` wants it. -/
theorem paramOk {L : Launch 𝕜} {off : Nat} {w : Width} {z : ℤ} (hl : MemRead.load L.param off w = some (.int z))
    (h0 : 0 ≤ z) (h1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hi : MemRead.intAt? L.param off w = some z := by simp [MemRead.intAt?, hl]
  refine ⟨by simp [ParamFits, hi], ?_, ?_⟩ <;> simp only [paramInt, hi, Option.getD_some]
  · exact h0
  · exact h1

/-- The launch that every template here assumes: 256 threads per CTA, `G` CTAs in a row, no clusters, fewer
than `2^31` threads, and parameter memory that holds `p`, each value nonnegative and fitting its width. -/
structure Params.Loaded (p : Params) (L : Launch 𝕜) (G : ℕ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  G1 : 256 * G ≤ 2 ^ 31
  load : ∀ x ∈ p, MemRead.load L.param x.1 x.2.1 = some (.int x.2.2) ∧ 0 ≤ x.2.2 ∧ x.2.2 < 2 ^ x.2.1.bits

section
variable {p : Params} {L : Launch 𝕜} {G : ℕ}

theorem Params.Loaded.fits (h : p.Loaded L G) : (elemSummary p.specs).LaunchFits block L := by
  have := h.G1
  refine ⟨h.ntid, rfl, by rw [h.nctaid]; show G < _; omega, by rw [h.nctaid]; norm_num, by rw [h.nctaid]; norm_num,
    fun q hq => Or.inl ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact paramOk (h.load x hx).1 (h.load x hx).2.1 (h.load x hx).2.2

theorem Params.Loaded.size (h : p.Loaded L G) : L.nctaid.size = G := by rw [h.nctaid]; simp [Dim3.size]

/-- Thread `(c, i)`'s index `256 c + i` in the grid. -/
theorem Params.Loaded.t_lt (h : p.Loaded L G) (c : Fin L.nctaid.size) (i : Fin 256) :
    256 * (c.val : ℤ) + i.val < 2 ^ 31 := by
  have := h.G1; have := h.size; have := c.isLt; have := i.isLt; omega

/-- A thread starts from the values that `Params.env` lists. -/
theorem Params.Loaded.env (h : p.Loaded L G) {n : ℕ} (c : Fin L.nctaid.size) (i : Fin n) :
    ∀ v z, p.env c.val i.val v = some z → gridEnvV L n c i v = some (.int z) := by
  have hc : c.val < G := h.size ▸ c.isLt
  intro v z hv
  unfold Params.env at hv
  split at hv
  · simp only [Option.some.injEq] at hv; subst hv; rfl
  · simp only [Option.some.injEq] at hv; subst hv
    simp [gridEnvV, threadEnv, Dim3.pos, h.nctaid, Nat.mod_eq_of_lt hc]
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hm := List.mem_of_find?_eq_some hx
    have he := List.find?_some hx
    simp only [decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (h.load x hm).1
  · cases hv

theorem Params.env_cell {cx tid a z : ℤ} {w : Width} : p.env cx tid (.initCell a w) = some z → False := nofun

/-- The compiler divides by the parameters at `off` and `off'` without a zero test. That is sound because they are positive. -/
theorem Params.Loaded.regMap (h : p.Loaded L G) (off off' : ℕ) {W S : ℤ} (hp : (off, .w32, W) ∈ p) (h1 : 1 ≤ W)
    (h2 : W < 2 ^ 31) (hp' : (off', .w32, S) ∈ p) (h1' : 1 ≤ S) (h2' : S < 2 ^ 31) (M₀ : Mem 𝕜) {n : ℕ}
    (c : Fin L.nctaid.size) (i : Fin n) : RegMapSound (nzRewrite2 off off') (gridEnvV L n c i) M₀ :=
  regMapSound_nzRewrite2 (by simp only [gridEnvV, threadEnv]; exact (h.load _ hp).1) h1 h2
    (by simp only [gridEnvV, threadEnv]; exact (h.load _ hp').1) h1' h2'
end

/-- The values that a branch table needs. -/
def TblOk (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (tbl : List (SymTerm × Bool)) : Prop :=
  ∀ x ∈ tbl, x.1.evalVal envV M₀ = some (.int (if x.2 then 1 else 0))

/-- What a template proves about a thread that has a window. `P` is its row's first output byte, `r` its
window, `n` the row length, `[lo, hi)` the output region, `wb` the bytes of a window's output. The branch
tables describe the thread, both paths write from `P + wb r` on, every read stays 8 bytes away from the
output region, and vector stores don't wrap. -/
structure Split.Ok (k : Split) (env : Var → Option ℤ) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (P r n lo hi wb : ℤ) : Prop where
  vtbl : k.K * r + k.K ≤ n → TblOk envV M₀ k.vec.tbl
  ttbl : n < k.K * r + k.K → TblOk envV M₀ k.tail.tbl
  gs : ∀ (j : ℕ) (hj : j < k.gs.length), k.gs[j].evalVal envV M₀ = some (.int (if n ≤ k.K * r + j then 1 else 0))
  vW : IsRun env k.vec.W (P + wb * r) k.vec.w
  tW : IsRun env k.tail.W (P + wb * r) k.tail.w
  aligned : (P + wb * r) % k.vec.w.bytes = 0 ∧ (P + wb * r) % k.tail.w.bytes = 0
  reads : ∀ rd ∈ k.vec.R ++ k.tail.R, ∃ x, rd.addr.eval env = some x ∧ (x + rd.width.bytes + 8 ≤ lo ∨ hi + 8 ≤ x)
  bases : ∀ bb ∈ k.vec.B ++ k.tail.B, ∃ x, bb.addr.eval env = some x ∧ x + bb.len * bb.width.bytes < 2 ^ 64
  vG : ∀ g ∈ k.vec.G, ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by nofun
  tG : ∀ (j : ℕ) (hj : j < k.tail.G.length), k.K * r + j < n →
    ∃ b : Bool, k.tail.G[j].evalVal envV M₀ = some (.int (if b then 1 else 0))

/-- A thread without a window exits. -/
theorem Params.Loaded.exit_ok {p : Params} {L : Launch 𝕜} {G : ℕ} (hp : p.Loaded L G) {off : ℕ} {T : ℤ}
    (hT : (off, .w32, T) ∈ p) (hT2 : T < 2 ^ 31) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 256)
    (ht : T ≤ 256 * (c.val : ℤ) + i.val) : TblOk (gridEnvV L 256 c i) M₀ [(noWindow off, true)] := by
  have h1 := hp.t_lt c i
  obtain ⟨hl, h0, -⟩ := hp.load _ hT
  have hc : c.val < G := hp.size ▸ c.isLt
  let env : Var → Option ℤ := fun
    | .tid => some i.val
    | .sreg .ctaidX => some c.val
    | .param o .w32 => if o = off then some T else none
    | _ => none
  have he : (noWindow off).eval env = some 1 := by
    have e4 := IntEval.tT_eval (env := env) (cx := c.val) (tid := i.val) rfl rfl (by omega) (by omega) (by omega) (by omega)
    refine (IntEval.eval_app2 e4 (IntEval.eval_var' (z := T) _ (by simp [env]))).trans ?_
    refine (IntEval.ev_setp ⟨by omega, by simp only [Width.bits]; omega⟩ ⟨h0, by simp only [Width.bits]; omega⟩).trans ?_
    simp [Cmp.eval, ht]
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  refine SymTerm.evalVal_of_eval M₀ (fun v z h => ?_) (fun a w z h => ?_) _ he
  · simp only [env] at h
    split at h
    · cases h; rfl
    · cases h; simp [gridEnvV, threadEnv, Dim3.pos, hp.nctaid, Nat.mod_eq_of_lt hc]
    · split_ifs at h with h2; cases h; subst h2; exact hl
    · cases h
  · cases h

/-- The sizes that fit together: a full window's cells fill its `wb` bytes, which hold `K` elements, as wide
as the tail's cells. -/
def Split.sizes (k : Split) (wb : ℤ) : Prop :=
  (k.vec.w.bytes : ℤ) * k.vec.W.length = wb ∧ wb = k.tail.w.bytes * k.K ∧ k.tail.W.length ≤ k.K ∧
    k.vec.w.bytes ≤ 8 ∧ k.tail.w.bytes ≤ 8 ∧ 0 < k.K

/-- The launch `L` fits the kernel's windows: the parameters `p` are loaded, rows `so` elements apart start at `o`,
and each thread `t < T` does what `k` records for window `t % W` of row `t / W`. Elements have `es` bytes, windows
`wb`. -/
structure Split.Fits (k : Split) (p : Params) (L : Launch 𝕜) (G : ℕ) (M₀ : Mem 𝕜) (o n W T so es wb : ℤ) : Prop where
  loaded : p.Loaded L G
  sizes : k.sizes wb
  elem : es = k.tail.w.bytes
  specs : p.specs = k.ps
  pW : (k.offW, .w32, W) ∈ p
  W1 : 1 ≤ W
  W2 : W < 2 ^ 31
  pT : (k.offT, .w32, T) ∈ p
  T1 : T < 2 ^ 31
  pS : ∃ S, (k.offS, .w32, S) ∈ p ∧ 1 ≤ S ∧ S < 2 ^ 31
  so0 : 0 ≤ so
  o0 : 0 ≤ o
  rows : n ≤ so ∨ T ≤ W
  threads : ∀ (c : Fin L.nctaid.size) (i : Fin 256), 256 * (c.val : ℤ) + i.val < T →
    k.Ok (p.env c.val i.val) (gridEnvV L 256 c i) M₀ (o + es * ((256 * (c.val : ℤ) + i.val) / W * so))
      ((256 * (c.val : ℤ) + i.val) % W) n o (o + es * (T / W * so) + wb * W) wb

/-- **The grid's final memory for a kernel that splits each row into windows.** Thread `t = 256 c + i`
handles window `r = t % W` of row `q = t / W`; the output row starts at `P = o + es q so`.

1. A full window's cell `j` ends at `P + wb r + w j` with the value that the full path stores there.
2. In a tail window, element `K r + j < n` ends at `P + wb r + es j` with the tail path's value.
3. Memory at least 8 bytes away from `[o, o + es (T / W) so + wb W)` is unchanged. -/
theorem Split.cells {k : Split} {body : Stmt} {L : Launch 𝕜} {M₀ : Mem 𝕜} {o so n T W es wb : ℤ}
    {p : Params} {G : ℕ} (hchk : k.check body = true) (hF : k.Fits p L G M₀ o n W T so es wb)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin 256), 256 * (c.val : ℤ) + i.val < T →
      k.K * ((256 * (c.val : ℤ) + i.val) % W) + k.K ≤ n → ∀ (j : ℕ) (hj : j < k.vec.W.length), ∃ v,
        g_f.global.rd (o + es * ((256 * (c.val : ℤ) + i.val) / W * so) + wb * ((256 * (c.val : ℤ) + i.val) % W) +
          k.vec.w.bytes * (j : ℤ)).toNat = some ⟨k.vec.w, v⟩ ∧
        ∀ u, k.vec.W[j].val.evalVal (gridEnvV L 256 c i) M₀ = some u → Val.Agree k.vec.w u v) ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin 256), 256 * (c.val : ℤ) + i.val < T →
      n < k.K * ((256 * (c.val : ℤ) + i.val) % W) + k.K → ∀ (j : ℕ) (hj : j < k.tail.W.length),
        k.K * ((256 * (c.val : ℤ) + i.val) % W) + j < n → ∃ v,
        g_f.global.rd (o + es * ((256 * (c.val : ℤ) + i.val) / W * so) + wb * ((256 * (c.val : ℤ) + i.val) % W) +
          es * (j : ℤ)).toNat = some ⟨k.tail.w, v⟩ ∧
        ∀ u, k.tail.W[j].val.evalVal (gridEnvV L 256 c i) M₀ = some u → Val.Agree k.tail.w u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + es * (T / W * so) + wb * W + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  obtain ⟨hp, hsz, rfl, hps, hW, hW1, hW2, hT, hT2, ⟨S, hS, hS1, hS2⟩, hso, ho, hrows, hok⟩ := hF
  obtain ⟨hv, hwb, htl, hv8, ht8, hK⟩ := hsz
  have hes : (0 : ℤ) < k.tail.w.bytes := by exact_mod_cast width_pos _
  have hwb0 : 0 ≤ wb := by rw [hwb]; positivity
  set P : Fin L.nctaid.size → Fin 256 → Path :=
    fun c i => k.path (256 * (c.val : ℤ) + i.val) ((256 * (c.val : ℤ) + i.val) % W) n T with hP
  -- a thread exits, or its path is `vec` or a tail, and the facts of `Split.Ok` apply
  have cases : ∀ c i, (T ≤ 256 * (c.val : ℤ) + i.val ∧ P c i = k.exit) ∨
      (256 * (c.val : ℤ) + i.val < T ∧ k.K * ((256 * (c.val : ℤ) + i.val) % W) + k.K ≤ n ∧ P c i = k.vec) ∨
      (256 * (c.val : ℤ) + i.val < T ∧ n < k.K * ((256 * (c.val : ℤ) + i.val) % W) + k.K ∧
        ∃ m : ℕ, (m : ℤ) = max (n - k.K * ((256 * (c.val : ℤ) + i.val) % W)) 0 ∧ P c i = k.tailP m) := by
    intro c i
    simp only [hP, path]
    split_ifs with h1 h2
    · exact .inl ⟨h1, rfl⟩
    · exact .inr (.inl ⟨by omega, h2, rfl⟩)
    · exact .inr (.inr ⟨by omega, by omega, _, by omega, rfl⟩)
  -- a window's bytes lie in its row
  have fits : ∀ c i, (P c i).W ≠ [] → 256 * (c.val : ℤ) + i.val < T ∧
      ((P c i).w.bytes : ℤ) * (P c i).W.length ≤ wb ∧
      wb * ((256 * (c.val : ℤ) + i.val) % W) + (P c i).w.bytes * (P c i).W.length ≤ k.tail.w.bytes * n ∧
      (o + k.tail.w.bytes * ((256 * (c.val : ℤ) + i.val) / W * so) + wb * ((256 * (c.val : ℤ) + i.val) % W)) %
        (P c i).w.bytes = 0 := by
    intro c i hne
    rcases cases c i with ⟨-, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> rw [h] at hne ⊢
    · exact (hne rfl).elim
    · refine ⟨ht, hv.le, ?_, (hok c i ht).aligned.1⟩
      have := mul_le_mul_of_nonneg_left hn hes.le
      rw [hv, hwb]; linarith
    · have hl : ((k.tailP m).W.length : ℤ) ≤ m := by simp only [tailP, List.length_take]; omega
      have hm0 : m ≠ 0 := fun h0 => hne (by simp [tailP, h0])
      have h1 := mul_le_mul_of_nonneg_left (hl.trans (show (m : ℤ) ≤ k.K by omega)) hes.le
      have h2 := mul_le_mul_of_nonneg_left (hl.trans (show (m : ℤ) ≤ n - k.K * ((256 * (c.val : ℤ) + i.val) % W) by omega)) hes.le
      exact ⟨ht, by rw [hwb]; exact h1, by rw [hwb]; rw [mul_sub] at h2; show _ + (k.tail.w.bytes : ℤ) * _ ≤ _; linarith,
        (hok c i ht).aligned.2⟩
  obtain ⟨hcells, hframe⟩ := grid_cells (E := elemSummary k.ps) (block := block) (ps := k.ps) (body := body) (rm := k.rm) (envI := fun c i => p.env c.val i.val)
    (tbl := fun c i => (P c i).tbl) (W := fun c i => (P c i).W) (R := fun c i => (P c i).R) (B := fun c i => (P c i).B)
    (G := fun c i => (P c i).G) (w := fun c i => (P c i).w)
    (base := fun c i => o + k.tail.w.bytes * ((256 * (c.val : ℤ) + i.val) / W * so) + wb * ((256 * (c.val : ℤ) + i.val) % W))
    (outLo := o) (outHi := o + k.tail.w.bytes * (T / W * so) + wb * W)
    (paramSpecsValid_of_check (by simp only [check, Bool.and_eq_true] at hchk; exact hchk.1.1.1.1)) (hps ▸ hp.fits) hp.cluster (by decide)
    (by simp only [check, Bool.and_eq_true] at hchk; exact hchk.1.1.1.2) (fun c i => hp.env c i) (fun _ _ _ _ _ => Params.env_cell)
    (hp.regMap k.offW k.offS hW hW1 hW2 hS hS1 hS2 M₀)
    (fun c i => runs_path hchk hK)
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> rw [h]
      · exact hp.exit_ok hT hT2 M₀ c i ht
      · exact (hok c i ht).vtbl hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hok c i ht).ttbl hn x hx
        · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hx
          refine ((hok c i ht).gs j hj).trans ?_
          simp only [decide_eq_true_eq]
          congr 2; split_ifs <;> first | rfl | omega)
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> rw [h]
      · nofun
      · exact (hok c i ht).vG
      · intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hg
        exact (hok c i ht).tG j (by omega) (by omega))
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> simp only [h]
      · exact fun j hj => absurd hj (Nat.not_lt_zero _)
      · exact (hok c i ht).vW
      · exact (hok c i ht).tW.take m)
    (fun c i hne => by
      obtain ⟨ht, h1, h2, h3⟩ := fits c i hne
      have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by positivity
      generalize 256 * (c.val : ℤ) + i.val = t at *
      have hq : 0 ≤ t / W := Int.ediv_nonneg ht0 (by omega)
      have hr : 0 ≤ t % W := Int.emod_nonneg _ (by omega)
      have hr1 : t % W + 1 ≤ W := Int.emod_lt_of_pos _ (by omega)
      have a1 := mul_nonneg hes.le (mul_nonneg hq hso)
      have a2 := mul_nonneg hwb0 hr
      have a3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by omega) ht.le : t / W ≤ T / W) hso) hes.le
      have a4 := mul_le_mul_of_nonneg_left hr1 hwb0
      rw [mul_add, mul_one] at a4
      exact ⟨by linarith, by linarith, by linarith, h3⟩)
    (fun c i c' i' hne hne' hcc => by
      obtain ⟨ht, h1, h2, -⟩ := fits c i hne
      obtain ⟨ht', h1', h2', -⟩ := fits c' i' hne'
      have hne : 256 * (c.val : ℤ) + i.val ≠ 256 * (c'.val : ℤ) + i'.val := fun h => hcc (by
        have := i.isLt; have := i'.isLt
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
      exact windows_apart hW1 hwb0 hne (fun h => by rw [h])
        (rows_apart hW1 hso hes.le (by positivity) (by positivity) ht ht'
          (hrows.imp_left fun h => mul_le_mul_of_nonneg_left h hes.le)) h1 h1' h2 h2')
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> simp only [h]
      · nofun
      · exact fun rd hrd => (hok c i ht).reads rd (List.mem_append_left _ hrd)
      · exact fun rd hrd => (hok c i ht).reads rd (List.mem_append_right _ (List.mem_of_mem_take hrd)))
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> simp only [h]
      · nofun
      · exact fun bb hbb => (hok c i ht).bases bb (List.mem_append_left _ hbb)
      · exact fun bb hbb => (hok c i ht).bases bb (List.mem_append_right _ hbb))
    (fun c i => by
      rcases cases c i with ⟨ht, h⟩ | ⟨ht, hn, h⟩ | ⟨ht, hn, m, hm, h⟩ <;> simp only [h]
      exacts [Nat.le_of_ble_eq_true rfl, hv8, ht8])
    hdisj hle8 hfit regs hsteps hfin
  refine ⟨fun c i ht hn j hj => ?_, fun c i ht hn j hj hjn => ?_, hframe⟩
  · have h : P c i = k.vec := by simp only [hP, path]; rw [ite_eq_right (by omega), ite_eq_left hn]
    have := hcells c i j (by rw [h]; exact hj)
    simp only [h] at this
    exact this
  · obtain ⟨m, hm, h⟩ : ∃ m : ℕ, (m : ℤ) = max (n - k.K * ((256 * (c.val : ℤ) + i.val) % W)) 0 ∧ P c i = k.tailP m :=
      ⟨(n - k.K * ((256 * (c.val : ℤ) + i.val) % W)).toNat, by omega, by simp only [hP, path]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    have hjm : j < (k.tailP m).W.length := by simp only [tailP, List.length_take]; omega
    have := hcells c i j (by rw [h]; exact hjm)
    simp only [h, tailP, List.getElem_take] at this
    exact this

/-- **Every element of every row**: element `k` of row `q` lies in window `r = k / K`, which some thread writes as
`Split.cells` says. -/
theorem Split.elements {k : Split} {body : Stmt} {L : Launch 𝕜} {M₀ : Mem 𝕜} {o so n T W es wb : ℤ}
    {p : Params} {G : ℕ} (hchk : k.check body = true) (hF : k.Fits p L G M₀ o n W T so es wb)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) {R : ℕ} (hT : T = R * W) (hn : n ≤ k.K * W) (hG : R * W ≤ 256 * G)
    {q e : ℕ} (hq : q < R) (he : (e : ℤ) < n) :
    ∃ (c : Fin L.nctaid.size) (i : Fin 256) (r : ℤ), r = (e / k.K : ℕ) ∧ 256 * (c.val : ℤ) + i.val < T ∧
      (256 * (c.val : ℤ) + i.val) / W = q ∧ (256 * (c.val : ℤ) + i.val) % W = r ∧
      (k.K * r + k.K ≤ n → ∀ (j : ℕ) (hj : j < k.vec.W.length), ∃ v,
        g_f.global.rd (o + es * (q * so) + wb * r + k.vec.w.bytes * (j : ℤ)).toNat = some ⟨k.vec.w, v⟩ ∧
        ∀ u, k.vec.W[j].val.evalVal (gridEnvV L 256 c i) M₀ = some u → Val.Agree k.vec.w u v) ∧
      (n < k.K * r + k.K → ∀ (j : ℕ) (hj : j < k.tail.W.length), k.K * r + j < n → ∃ v,
        g_f.global.rd (o + es * (q * so) + wb * r + es * (j : ℤ)).toNat = some ⟨k.tail.w, v⟩ ∧
        ∀ u, k.tail.W[j].val.evalVal (gridEnvV L 256 c i) M₀ = some u → Val.Agree k.tail.w u v) := by
  obtain ⟨hvec, htail, -⟩ := Split.cells hchk hF hdisj hle8 hfit regs hsteps hfin
  have hsize := hF.loaded.size
  obtain ⟨c, i, hc, hi, ht, hq', hr'⟩ := thread_of_element hF.W1 hF.sizes.2.2.2.2.2 hn hG hq he
  rw [← hT] at ht
  have hv := hvec ⟨c, by omega⟩ ⟨i, hi⟩ ht
  have htl := htail ⟨c, by omega⟩ ⟨i, hi⟩ ht
  simp only [hq', hr'] at hv htl
  exact ⟨⟨c, by omega⟩, ⟨i, hi⟩, _, rfl, ht, hq', hr', hv, htl⟩

theorem IsRun.nil {env : Var → Option ℤ} {base : ℤ} {w : Width} : IsRun env [] base w := nofun

theorem IsRun.cons {env : Var → Option ℤ} {x : SymGlobalWrite} {W : List SymGlobalWrite} {base : ℤ} {w : Width}
    (h : x.guard = .const 1 ∧ x.width = w ∧ x.addr.eval env = some base) (hW : IsRun env W (base + w.bytes) w) : IsRun env (x :: W) base w := by
  rintro (_ | j) hj
  · simpa using h
  · obtain ⟨h1, h2, h3⟩ := hW j (by simpa using hj)
    exact ⟨h1, h2, h3.trans (by congr 1; push_cast; ring)⟩

/-- `is_run h` proves `IsRun env W base w` for a list of writes whose addresses are nodes with known
values (`value h`). -/
macro "is_run " h:term:max : tactic => `(tactic|
  repeat' first
    | exact IsRun.nil
    | refine IsRun.cons ⟨rfl, rfl, Eq.trans (by value $h) (congrArg some (by (try simp only [Width.bytes]) <;> first | rfl | omega | (push_cast; ring)))⟩ ?_)

/-! Tactics for `Split.Ok`. In each, `h` is the hypothesis that the value theorems (`e52 h`) take, and the
bounds come from the context by `omega`. -/

theorem dec_of_val {p : Params} {cx tid : ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {z z' : ℤ}
    (henv : ∀ v z, p.env cx tid v = some z → envV v = some (.int z)) (h : x.eval (p.env cx tid) = some z) (hz : z = z') : x.evalVal envV M₀ = some (.int z') := by
  subst hz; exact SymTerm.evalVal_of_eval M₀ henv (fun a w z h => (Params.env_cell h).elim) x h

/-- `Split.sizes` for a concrete kernel. -/
macro "split_sizes" : tactic => `(tactic| exact ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
  Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)

/-- Splits a goal or goals `∀ x ∈ [a, b, …], P x` into `P a`, `P b`, …. -/
macro "each_mem" : tactic => `(tactic| (
  try simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, List.not_mem_nil, false_imp_iff, implies_true]
  try repeat' apply And.intro))

/-- `TblOk` for a literal table, from the guards' values. `env` is `Params.Loaded.env` for the thread. -/
macro "path_tbl " env:term:max h:term:max : tactic => `(tactic| (
  unfold TblOk
  try dsimp only [$(Lean.mkIdent `kernel):ident]
  each_mem
  all_goals exact dec_of_val $env (by value $h) (by
    (try simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]) <;>
      first | rfl | omega | (split_ifs <;> first | rfl | omega))))

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := nofun
theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.2 ⟨h, hl⟩

/-- Two paths' reads or store bases, from their addresses' values. -/
macro "path_reads " h:term:max : tactic => `(tactic| (
  refine List.forall_mem_append.2 ⟨?_, ?_⟩
  all_goals repeat' first
    | exact all_nil
    | refine all_cons ⟨_, by value $h, by simp only [Width.bytes]; first | omega | (push_cast; omega)⟩ ?_))

/-- `Params.Loaded` for the file's `params`, from the launch's hypotheses in the context. -/
macro "params_loaded" : tactic => `(tactic| (
  refine ⟨‹_›, ‹_›, ‹_›, ‹_›, ?_⟩
  dsimp only [$(Lean.mkIdent `params):ident]
  each_mem
  all_goals first | assumption | ((try simp only [Width.bits]) <;> omega)))

/-- For each local `0 ≤ s`, adds that the row offset `T / W * s` and the step offset `W * s` are not negative. -/
elab "row_offsets " hW:ident hT:ident : tactic => Lean.Elab.Tactic.withMainContext do
  for d in ← Lean.getLCtx do
    let ty ← Lean.instantiateMVars d.type
    if d.isImplementationDetail || !ty.isAppOfArity ``LE.le 4 then continue
    unless (ty.getArg! 2).nat? == some 0 || (ty.getArg! 2).int? == some 0 do continue
    unless (ty.getArg! 3).isFVar do continue
    let s ← Lean.Elab.Term.exprToSyntax d.toExpr
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      have := qle $hW $hT $s
      have := mul_nonneg (le_trans zero_le_one $hW) $s)))

/-- `Params.Loaded` for the file's `params`, from the launch `hL`. -/
macro "launch_loaded " hL:ident : tactic => `(tactic| (
  have hW := ($hL).W1
  have hT := ($hL).T0
  obtain ⟨⟩ := $hL
  row_offsets hW hT
  try simp only [mul_assoc] at *
  params_loaded))

/-- The file's `Facts` for a thread `256 c + i < T`, from the launch `hL`. -/
macro "launch_facts " hL:ident c:ident i:ident ht:ident : tactic => `(tactic| (
  have h1 := ($hL).loaded.t_lt $c $i
  have h0 : 0 ≤ 256 * (($c).val : ℤ) + ($i).val := by omega
  have hW := ($hL).W1
  obtain ⟨⟩ := $hL
  unfold $(Lean.mkIdent `Facts)
  repeat' with_reducible refine And.intro ?_ ?_
  all_goals first
    | with_reducible exact ThreadOk.of (by omega) (by omega) (by omega) h1 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | with_reducible exact StepOk.of hW h0 ‹_› ‹_›
    | (with_reducible refine RowOk.of (k := ?k) hW h0 $ht ‹_› ‹_› ‹_› ‹_› ?hend ?hx ?hs ?h
       case hs => with_reducible assumption
       case h => rfl
       case hx => first | with_reducible assumption | omega
       case hend => first | with_reducible assumption | linarith)
    | (with_reducible refine RowOk.of (k := 1) hW h0 $ht ‹_› ‹_› ‹_› ‹_› ?hend ?hx (Int.emod_one _) ?h
       case h => rfl
       case hx => first | with_reducible assumption | exact Int.emod_one _
       case hend => first | with_reducible assumption | linarith)
    | assumption))

/-- `Split.Ok` for the file's `kernel`, whose windows have `K` elements. `env` is `Params.Loaded.env` for the thread. The
values of the tail's leftover guards, if it has any, remain to be shown. -/
macro "split_ok " K:num env:term:max h:term:max : tactic => `(tactic| (refine {
  vtbl := fun hn => by replace hn : (($K : ℕ) : ℤ) * _ + (($K : ℕ) : ℤ) ≤ _ := hn; push_cast at hn; path_tbl $env $h
  ttbl := fun hn => by replace hn : _ < (($K : ℕ) : ℤ) * _ + (($K : ℕ) : ℤ) := hn; push_cast at hn; path_tbl $env $h
  gs := fun j hj => by
    first
      | exact absurd hj (Nat.not_lt_zero _)
      | (replace hj : j < $K := hj
         interval_cases j <;> exact dec_of_val $env (by value $h)
           (by simp only [$(Lean.mkIdent `kernel):ident]; push_cast; split_ifs <;> first | rfl | omega))
  vW := by dsimp only [$(Lean.mkIdent `kernel):ident]; is_run $h
  tW := by dsimp only [$(Lean.mkIdent `kernel):ident]; is_run $h
  aligned := by simp only [$(Lean.mkIdent `kernel):ident, Width.bytes]; push_cast; omega
  reads := by dsimp only [$(Lean.mkIdent `kernel):ident]; path_reads $h
  bases := by dsimp only [$(Lean.mkIdent `kernel):ident]; path_reads $h
  tG := ?_ } <;> try exact fun j hj => absurd hj (Nat.not_lt_zero _)))

/-- `Split.Fits` for the file's `kernel` and `params`, from the launch `hL`, up to what each thread does. -/
macro "launch_fits_threads " hL:ident : tactic => do
  let ps := Lean.mkIdent `params; let k := Lean.mkIdent `kernel
  `(tactic| refine {
    loaded := ($hL).loaded
    sizes := by split_sizes
    elem := rfl
    specs := rfl
    pW := by simp [$k:ident, $ps:ident]
    W1 := ($hL).W1
    W2 := by have := ($hL).W2; omega
    pT := by simp [$k:ident, $ps:ident]
    T1 := ($hL).T1
    pS := by
      first
        | (refine ⟨_, ?_, ($hL).S01, ($hL).S02⟩; simp [$k:ident, $ps:ident])
        | (refine ⟨_, ?_, ($hL).W1, by have := ($hL).W2; omega⟩; simp [$k:ident, $ps:ident])
    so0 := ($hL).so0
    o0 := ($hL).o0
    rows := ($hL).rows
    threads := ?_ })

/-- `Split.Fits` for the file's `kernel` and `params`, from the launch `hL`. Windows have `K` elements, and the launch's
fields `[sepA, …]` keep the inputs apart from the output. -/
macro "launch_fits " K:num hL:ident " [" seps:ident,* "]" : tactic => do
  let names := seps.getElems
  let vals ← names.mapM fun s => `(($hL).$s)
  `(tactic| (
    launch_fits_threads $hL
    intro c i ht
    have h := $(Lean.mkIdent `facts) $hL c i ht
    have henv := ($hL).loaded.env c i
    have hf := h; simp only [$(Lean.mkIdent `Facts):ident, ThreadOk, RowOk, StepOk] at hf
    $[have $names := $vals]*
    try simp only [mul_assoc] at $names*
    generalize (256 * (c.val : ℤ) + i.val) / _ = q at *
    generalize (256 * (c.val : ℤ) + i.val) % _ = r at *
    split_ok $K henv h))

/-! Equal operands give equal values. -/

section
variable {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y z x' y' z' : SymTerm}

theorem app1_congr {f : Fn1} (h : x.evalVal env M = x'.evalVal env' M) :
    (SymTerm.app1 f x).evalVal env M = (SymTerm.app1 f x').evalVal env' M := by simp only [SymTerm.evalVal, h]

theorem app2_congr {f : Fn2} (hf : WarpEnv.fn2EnvFree f = true) (h1 : x.evalVal env M = x'.evalVal env' M)
    (h2 : y.evalVal env M = y'.evalVal env' M) : (SymTerm.app2 f x y).evalVal env M = (SymTerm.app2 f x' y').evalVal env' M := by
  simp only [SymTerm.evalVal, h1, h2, WarpEnv.fn2_evalVal_congr (e₁ := env) (e₂ := env') M hf]

theorem app3_congr {f : Fn3} (hf : WarpEnv.fn3EnvFree f = true) (h1 : x.evalVal env M = x'.evalVal env' M)
    (h2 : y.evalVal env M = y'.evalVal env' M) (h3 : z.evalVal env M = z'.evalVal env' M) :
    (SymTerm.app3 f x y z).evalVal env M = (SymTerm.app3 f x' y' z').evalVal env' M := by
  cases f <;> try simp [WarpEnv.fn3EnvFree] at hf
  all_goals simp only [SymTerm.evalVal, h1, h2, h3]

theorem val_congr {p : Params} {cx tid a b : ℤ} (henv : ∀ v z, p.env cx tid v = some z → env v = some (.int z))
    (h : x.eval (p.env cx tid) = some a) (hz : a = b) : x.evalVal env M = (SymTerm.const b).evalVal env' M :=
  dec_of_val henv h hz

theorem const_congr {a b : ℤ} (h : a = b) : (SymTerm.const a).evalVal env M = (SymTerm.const b).evalVal env' M := by
  subst h; rfl
end

/-- `same_val henv h [hU, …]` proves that a stored value equals its spec, `x.evalVal env M = y.evalVal env' M`:
both apply the same functions to loads from equal addresses. `hU, …` say that a value function `ut` depends
on its operands' values only. -/
macro "same_val " env:term:max h:term:max " [" hs:term,* "]" : tactic => do
  let us ← hs.getElems.mapM fun u => `(tacticSeq| apply $u)
  `(tactic| repeat' first
    | exact val_congr $env (by value $h) (by first | omega | (push_cast; ring))
    | exact const_congr (by first | omega | (push_cast; ring))
    $[| $us]*
    | refine app1_congr ?_
    | refine app2_congr (by first | assumption | rfl) ?_ ?_
    | refine app3_congr (by first | assumption | rfl) ?_ ?_ ?_)

/-- Takes the branch of each `if` that arithmetic decides. -/
macro "if_pos_neg" : tactic => `(tactic| repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])

/-- Two statements that differ only in how they write their integers. -/
syntax "int_congr" : tactic
macro_rules | `(tactic| int_congr) => `(tactic| first
  | rfl
  | omega
  | (push_cast; omega)
  | (refine congrArg Int.toNat ?_; int_congr)
  | (refine funext fun _ => ?_; int_congr)
  | (refine forall_congr fun _ => ?_; int_congr)
  | (congr 1 <;> int_congr))

/-- Proves a family's `every_element` from `Split.elements`, with the theorem's hypotheses by their usual names. Windows
have `K` elements and a full window's cells hold `m`. `[vecSpec, …]` are the definitions in which the statement gives
the stored values, and `[hU, …]` say that a value function depends on its operands' values only. `chk` is the path
check and `fit` the launch's `Split.Fits`. -/
macro "every_element " K:num m:num " from " chk:term:max fit:term:max " [" defs:Lean.Parser.Tactic.simpLemma,* "]"
    " [" hs:term,* "]" : tactic => do
  let id := Lean.mkIdent
  `(tactic| (
    obtain ⟨c, i, r, hr, ht, hq', hr', hvec, htail⟩ := Split.elements $chk $fit
      $(id `hdisj) $(id `hle8) $(id `hfit) $(id `regs) $(id `hrun) $(id `hfin) $(id `hT) (by first | assumption | (push_cast; omega)) $(id `hG) $(id `hq) $(id `hk)
    have h := $(id `facts) $(id `hL) c i ht
    have henv := ($(id `hL)).loaded.env c i
    rw [hq', hr'] at h
    have hf := h; simp only [$(id `Facts):ident, ThreadOk, RowOk, StepOk] at hf
    obtain ⟨e, j, hj, he⟩ : ∃ e j : ℕ, j < $K ∧ $(id `k) = $K * e + j :=
      ⟨_, _, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
    subst he
    have hr : r = e := hr.trans (congrArg Nat.cast (by show ($K * e + j) / $K = e; omega))
    subst hr
    have d : ($K * e + j) / $K = e ∧ ($K * e + j) % $K = j ∧ ($K * e + j) / 2 = $K / 2 * e + j / 2 ∧
        ($K * e + j) / 4 = $K / 4 * e + j / 4 ∧ ($K / 2 * e + j / 2) % 2 = j / 2 % 2 := by omega
    try simp only [d]
    -- a full window or the tail, in one statement or in two
    first | refine ⟨fun hn => ?_, fun hn => ?_⟩ | rcases le_or_gt ($K * (e : ℤ) + $K) $(id `n) with hn | hn
    · obtain ⟨m, hm⟩ : ∃ m, m = j / $m := ⟨_, rfl⟩
      obtain ⟨v, hrd, hag⟩ := hvec (show (($K : ℕ) : ℤ) * e + (($K : ℕ) : ℤ) ≤ _ by omega) m (show m < $K / $m by omega)
      dsimp only [$(id `kernel):ident, Width.bytes] at hrd
      refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
      interval_cases j <;> (subst hm; (try simp only [Nat.reduceDiv, Nat.reduceMod]); (dsimp only [$defs,*]; if_pos_neg); same_val henv h [$hs,*])
    · obtain ⟨v, hrd, hag⟩ := htail (show _ < (($K : ℕ) : ℤ) * e + (($K : ℕ) : ℤ) by omega) j hj
        (show (($K : ℕ) : ℤ) * e + (j : ℤ) < _ by push_cast at *; omega)
      dsimp only [$(id `kernel):ident, Width.bytes] at hrd
      refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
      interval_cases j <;> ((dsimp only [$defs,*]; if_pos_neg); same_val henv h [$hs,*])))

/-- `every_element` with the usual check `hP.check` and launch `hL`. -/
macro "every_element " K:num m:num " [" defs:Lean.Parser.Tactic.simpLemma,* "]" " [" hs:term,* "]" : tactic =>
  `(tactic| every_element $K $m from ($(Lean.mkIdent `hP)).check ($(Lean.mkIdent `fits) $(Lean.mkIdent `hL) $(Lean.mkIdent `M₀))
      [$defs,*] [$hs,*])

/-- `every_element` for a kernel whose windows have one element: there is no tail. -/
macro "only_element " "[" defs:Lean.Parser.Tactic.simpLemma,* "]" " [" hs:term,* "]" : tactic => do
  let id := Lean.mkIdent
  `(tactic| (
    obtain ⟨c, i, r, hr, ht, hq', hr', hvec, -⟩ := Split.elements ($(id `hP)).check ($(id `fits) $(id `hL) $(id `M₀))
      $(id `hdisj) $(id `hle8) $(id `hfit) $(id `regs) $(id `hrun) $(id `hfin) $(id `hT)
      (show _ ≤ ((1 : ℕ) : ℤ) * _ by push_cast; omega) $(id `hG) $(id `hq) $(id `hk)
    have h := $(id `facts) $(id `hL) c i ht
    have henv := ($(id `hL)).loaded.env c i
    rw [hq', hr'] at h
    have hf := h; simp only [$(id `Facts):ident, ThreadOk, RowOk, StepOk] at hf
    replace hr : r = ($(id `k) / 1 : ℕ) := hr
    obtain ⟨v, hrd, hag⟩ := hvec (show ((1 : ℕ) : ℤ) * r + ((1 : ℕ) : ℤ) ≤ _ by omega) 0 Nat.one_pos
    dsimp only [$(id `kernel):ident, Width.bytes] at hrd
    refine ⟨v, Eq.trans (by int_congr) hrd, fun u hu => hag u (Eq.trans ?_ hu)⟩
    (dsimp only [$defs,*]; if_pos_neg)
    same_val henv h [$hs,*]))

end Sol
