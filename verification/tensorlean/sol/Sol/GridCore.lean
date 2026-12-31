import Sol.PathGrid
import Sol.F32Paths
import Sol.NodeEval
import Mathlib.Tactic.IntervalCases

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
open Sol.AddConc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `W` writes the values `vals` to adjacent `w`-wide cells from byte `base` on, unconditionally. -/
def IsRun (env : Var → Option ℤ) (W : List SymGlobalWrite) (base : ℤ) (w : Width) (vals : List SymTerm) : Prop :=
  W.length = vals.length ∧ ∀ (j : ℕ) (hj : j < W.length) (hv : j < vals.length),
    W[j].guard = .const 1 ∧ W[j].width = w ∧ W[j].addr.eval env = some (base + w.bytes * (j : ℤ)) ∧
      W[j].val = vals[j]

theorem IsRun.nil {env : Var → Option ℤ} {base : ℤ} {w : Width} : IsRun env [] base w [] :=
  ⟨rfl, fun j hj => by simp at hj⟩

theorem IsRun.take {env : Var → Option ℤ} {W : List SymGlobalWrite} {base : ℤ} {w : Width} {vals : List SymTerm}
    (h : IsRun env W base w vals) (m : ℕ) : IsRun env (W.take m) base w (vals.take m) := by
  refine ⟨by simp [h.1], fun j hj hv => ?_⟩
  simp only [List.length_take] at hj hv
  simpa using h.2 j (by omega) (by omega)

theorem width_pos (w : Width) : 0 < w.bytes := by cases w <;> simp [Width.bytes]

theorem mkDec_sound {tbl : List (SymTerm × Bool)} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (htbl : ∀ p ∈ tbl, p.1.evalVal env M₀ = some (.int (if p.2 then 1 else 0))) :
    ∀ g b, F32.mkDec tbl g = some b → g.evalVal env M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold F32.mkDec at h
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
    {vals : Fin L.nctaid.size → Fin E.ntid → List SymTerm} {outLo outHi : ℤ}
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hblock : block.x < 2 ^ 32 ∧ block.y < 2 ^ 32 ∧ block.z < 2 ^ 32 ∧ block.size < 2 ^ 32)
    (hnc : stmtIsNoCollAsync body = true)
    (henv : ∀ c i v z, envI c i v = some z → gridEnvV L E.ntid c i v = some (.int z))
    (hcell : ∀ c i a w z, envI c i (.initCell a w) = some z → False)
    (hrm : ∀ c i, RegMapSound rm (gridEnvV L E.ntid c i) M₀)
    (hrun : ∀ c i, F32.checkRun (pathExec block ps rm (F32.mkDec (tbl c i)) initPureRegs0 body)
      (W c i) (R c i) (B c i) (G c i) = true)
    (htbl : ∀ c i, ∀ p ∈ tbl c i, p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)))
    (hG : ∀ c i, ∀ g ∈ G c i, ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (hW : ∀ c i, IsRun (envI c i) (W c i) (base c i) (w c i) (vals c i))
    (hout : ∀ c i, vals c i ≠ [] → outLo ≤ base c i ∧ base c i + (w c i).bytes * (vals c i).length ≤ outHi ∧
      0 ≤ base c i ∧ base c i % (w c i).bytes = 0)
    (hapart : ∀ c i c' i', vals c i ≠ [] → vals c' i' ≠ [] → ¬ (c = c' ∧ i = i') →
      base c i + (w c i).bytes * (vals c i).length ≤ base c' i' ∨
        base c' i' + (w c' i').bytes * (vals c' i').length ≤ base c i)
    (hR : ∀ c i, ∀ rd ∈ R c i, ∃ x, rd.addr.eval (envI c i) = some x ∧
      (x + rd.width.bytes + 8 ≤ outLo ∨ outHi + 8 ≤ x))
    (hB : ∀ c i, ∀ bb ∈ B c i, ∃ x, bb.addr.eval (envI c i) = some x ∧ x + bb.len * bb.width.bytes < 2 ^ 64)
    (hw8 : ∀ c i, (w c i).bytes ≤ 8) (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (j : ℕ) (hj : j < (vals c i).length), ∃ v,
      g_f.global.rd (base c i + (w c i).bytes * (j : ℤ)).toNat = some ⟨w c i, v⟩ ∧
      ∀ u, (vals c i)[j].evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree (w c i) u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ outLo ∨ outHi + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  have ev : ∀ c i {x : SymTerm} {z : ℤ}, x.eval (envI c i) = some z →
      x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) := fun c i x z h =>
    SymTerm.evalVal_of_eval M₀ (henv c i) (fun a w z h => (hcell c i a w z h).elim) x h
  choose res hres hw hr hb hg using fun c i => F32.of_checkRun (hrun c i)
  -- where a write runs: cell `j` of its thread's run
  have at_ : ∀ {c i} {sw : SymGlobalWrite} {x : ℕ}, sw ∈ W c i → sw.RunsAt (gridEnvV L E.ntid c i) M₀ x →
      sw.width = w c i ∧ ∃ j, ∃ hj : j < (vals c i).length,
        (x : ℤ) = base c i + (w c i).bytes * (j : ℤ) ∧ sw.val = (vals c i)[j] := by
    intro c i sw x hsw hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsw
    have hv : j < (vals c i).length := (hW c i).1 ▸ hj
    obtain ⟨_, h1, h2, h3⟩ := (hW c i).2 j hj hv
    have h4 := hx.2.1
    rw [ev c i h2, Option.some.injEq, Val.int.injEq] at h4
    exact ⟨h1, j, hv, h4.symm, h3⟩
  have inside : ∀ {c i} {j : ℕ}, j < (vals c i).length → vals c i ≠ [] ∧
      ((w c i).bytes : ℤ) * j + (w c i).bytes ≤ (w c i).bytes * (vals c i).length ∧ (0 : ℤ) ≤ (w c i).bytes * j := by
    intro c i j hj
    refine ⟨fun h => by simp [h] at hj, ?_, by positivity⟩
    have : ((j : ℤ) + 1) ≤ (vals c i).length := by exact_mod_cast hj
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
    (fun _ _ => rm) (fun c i => F32.mkDec (tbl c i)) res hps hL hcluster hblock.1 hblock.2.1 hblock.2.2.1 hblock.2.2.2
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
      rw [((hW c i).2 j hj ((hW c i).1 ▸ hj)).2.1]; exact hw8 c i)
    hsteps hfin
  refine ⟨fun c i j hj => ?_, fun x hx => hframe x ?_⟩
  · obtain ⟨hn, ha, hb0⟩ := inside hj
    obtain ⟨_, _, h0, hal⟩ := hout c i hn
    have hjW : j < (W c i).length := (hW c i).1.symm ▸ hj
    obtain ⟨hg1, hwd, had, hvl⟩ := (hW c i).2 j hjW hj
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
    obtain ⟨rfl, rfl, -, -, hv⟩ := one (List.getElem_mem hjW) hsw' hruns hr' (by omega) (by omega)
    rw [hwd] at hrd hag
    exact ⟨v, hrd, fun u hu => hag u (by rw [← hv, hvl]; exact hu)⟩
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

/-- One path of a thread: its branch decisions, and the writes, reads, vector-store bases and leftover
guards that the executor records for them. `vals` lists the stored values in address order. -/
structure Path where
  tbl : List (SymTerm × Bool)
  W : List SymGlobalWrite := []
  R : List SymGlobalRead := []
  B : List SymStvBase := []
  G : List SymTerm := []
  vals : List SymTerm := []

/-- Path `p` is thread `t`'s, and does what a kernel that splits rows into windows should: the thread
writes from byte `P + wb r` on (`P` its row's first output byte, `r` its window), at most `wb` bytes and
inside the row of `n` elements of `es` bytes, and its reads stay 8 bytes away from the output region
`[lo, hi)`. Threads from `T` on write nothing. -/
structure Path.Ok (p : Path) (env : Var → Option ℤ) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (t P r n T lo hi es wb : ℤ) (w : Width) : Prop where
  tbl : ∀ x ∈ p.tbl, x.1.evalVal envV M₀ = some (.int (if x.2 then 1 else 0))
  writes : IsRun env p.W (P + wb * r) w p.vals
  fits : p.vals = [] ∨ t < T ∧ (w.bytes : ℤ) * p.vals.length ≤ wb ∧
    wb * r + w.bytes * p.vals.length ≤ es * n ∧ (P + wb * r) % w.bytes = 0
  reads : ∀ rd ∈ p.R, ∃ x, rd.addr.eval env = some x ∧ (x + rd.width.bytes + 8 ≤ lo ∨ hi + 8 ≤ x)
  bases : ∀ bb ∈ p.B, ∃ x, bb.addr.eval env = some x ∧ x + bb.len * bb.width.bytes < 2 ^ 64
  guards : ∀ g ∈ p.G, ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))

/-- **The grid's final memory for a kernel that splits each row into windows**, from each thread's path
(`Path.Ok`; thread `t = 256 c + i` handles window `t % W` of row `t / W`): every written cell ends with its thread's value, and memory at least 8
bytes away from the output region is unchanged. -/
theorem window_cells
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜} {body : Stmt}
    {rm : SymTerm → SymTerm} {envI : Fin L.nctaid.size → Fin E.ntid → Var → Option ℤ}
    {p : Fin L.nctaid.size → Fin E.ntid → Path} {o so n T Wn es wb : ℤ} {w : Width}
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hE : E.ntid ≤ 256) (hW1 : 1 ≤ Wn) (hso : 0 ≤ so) (ho : 0 ≤ o) (hrows : es * n ≤ es * so ∨ T ≤ Wn)
    (hnc : stmtIsNoCollAsync body = true)
    (henv : ∀ c i v z, envI c i v = some z → gridEnvV L E.ntid c i v = some (.int z))
    (hcell : ∀ c i a w z, envI c i (.initCell a w) = some z → False)
    (hrm : ∀ c i, RegMapSound rm (gridEnvV L E.ntid c i) M₀)
    (hrun : ∀ c i, F32.checkRun (pathExec block ps rm (F32.mkDec (p c i).tbl) initPureRegs0 body)
      (p c i).W (p c i).R (p c i).B (p c i).G = true)
    (hp : ∀ c i, (p c i).Ok (envI c i) (gridEnvV L E.ntid c i) M₀ (256 * (c.val : ℤ) + i.val)
      (o + es * ((256 * (c.val : ℤ) + i.val) / Wn * so)) ((256 * (c.val : ℤ) + i.val) % Wn) n T
      o (o + es * (T / Wn * so) + wb * Wn) es wb w)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (hblock : block.x < 2 ^ 32 ∧ block.y < 2 ^ 32 ∧ block.z < 2 ^ 32 ∧ block.size < 2 ^ 32 := by decide)
    (hw8 : w.bytes ≤ 8 := by decide) (hes : 0 ≤ es := by norm_num) (hwb : 0 ≤ wb := by norm_num) :
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (j : ℕ) (hj : j < (p c i).vals.length), ∃ v,
      g_f.global.rd (o + es * ((256 * (c.val : ℤ) + i.val) / Wn * so) + wb * ((256 * (c.val : ℤ) + i.val) % Wn) +
        w.bytes * (j : ℤ)).toNat = some ⟨w, v⟩ ∧
      ∀ u, (p c i).vals[j].evalVal (gridEnvV L E.ntid c i) M₀ = some u → Val.Agree w u v) ∧
    (∀ x : ℕ, (x : ℤ) + 8 ≤ o ∨ o + es * (T / Wn * so) + wb * Wn + 8 ≤ x → g_f.global.rd x = M₀.rd x) := by
  refine grid_cells hps hL hcluster hblock hnc henv hcell hrm hrun (fun c i => (hp c i).tbl)
    (fun c i => (hp c i).guards) (fun c i => (hp c i).writes) ?_ ?_ (fun c i => (hp c i).reads)
    (fun c i => (hp c i).bases) (fun _ _ => hw8) hdisj hle8 hfit regs hsteps hfin
  · intro c i hne
    obtain ⟨ht, h1, h2, h3⟩ := (hp c i).fits.resolve_left hne
    have ht0 : 0 ≤ 256 * (c.val : ℤ) + i.val := by positivity
    generalize 256 * (c.val : ℤ) + i.val = t at *
    have hq : 0 ≤ t / Wn := Int.ediv_nonneg ht0 (by omega)
    have hr : 0 ≤ t % Wn := Int.emod_nonneg _ (by omega)
    have hr1 : t % Wn + 1 ≤ Wn := Int.emod_lt_of_pos _ (by omega)
    have a1 := mul_nonneg hes (mul_nonneg hq hso)
    have a2 := mul_nonneg hwb hr
    have a3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by omega) ht.le : t / Wn ≤ T / Wn) hso) hes
    have a4 := mul_le_mul_of_nonneg_left hr1 hwb
    rw [mul_add, mul_one] at a4
    exact ⟨by linarith, by linarith, by linarith, h3⟩
  · intro c i c' i' hne hne' hcc
    obtain ⟨ht, h1, h2, -⟩ := (hp c i).fits.resolve_left hne
    obtain ⟨ht', h1', h2', -⟩ := (hp c' i').fits.resolve_left hne'
    have hne : 256 * (c.val : ℤ) + i.val ≠ 256 * (c'.val : ℤ) + i'.val := fun h => hcc (by
      have := i.isLt; have := i'.isLt
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
    exact windows_apart hW1 hwb hne (fun h => by rw [h])
      (rows_apart hW1 hso hes (by positivity) (by positivity) ht ht' hrows) h1 h1' h2 h2'

/-- `is_run h m` proves `IsRun env W base w vals` for lists of `m` writes whose addresses are nodes with
known values (`value h`). -/
macro "is_run " h:term:max m:num : tactic =>
  `(tactic| (refine ⟨rfl, fun j hj hv => ?_⟩
             replace hj : j < $m := hj
             interval_cases j <;> exact ⟨rfl, rfl, Eq.trans (by value $h) (by congr 1 <;> simp only [Width.bytes] <;> (push_cast; ring)), rfl⟩))

/-! Tactics for `Path.Ok`. In each, `h` is the hypothesis that the value theorems (`e52 h`) take, and the
bounds come from the context by `omega`. -/

theorem dec_of_val {env : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {z z' : ℤ}
    (henv : ∀ v z, env v = some z → envV v = some (.int z)) (hcell : ∀ a w z, env (.initCell a w) = some z → False)
    (h : x.eval env = some z) (hz : z = z') : x.evalVal envV M₀ = some (.int z') := by
  subst hz; exact SymTerm.evalVal_of_eval M₀ henv (fun a w z h => (hcell a w z h).elim) x h

/-- Splits a goal or goals `∀ x ∈ [a, b, …], P x` into `P a`, `P b`, …. -/
macro "each_mem" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, List.not_mem_nil, false_imp_iff, implies_true]
  try repeat' apply And.intro))

/-- A path's branch decisions, from the guards' values. -/
macro "path_tbl " env:term:max cell:term:max h:term:max : tactic => `(tactic| (
  each_mem
  all_goals exact dec_of_val $env $cell (by value $h) (by
    (try simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]) <;>
      first | rfl | omega | (split_ifs <;> first | rfl | omega))))

/-- A path's reads or store bases, from their addresses' values. -/
macro "path_reads " h:term:max : tactic => `(tactic| (
  each_mem
  all_goals exact ⟨_, by value $h, by simp only [Width.bytes]; push_cast; omega⟩))

/-- The common summary: 256 threads per CTA, and every parameter used as an integer. -/
def elemSummary (ps : List ParamSpec) : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with
      guard := ps.foldr (fun p t => .app2 (.ibin .add ⟨.b, .w64⟩) (.var (.param p.1 p.2.1)) t) (.const 0) }] }


/-- A launch of `G` CTAs in a row, whose parameters hold integers that fit their widths, fits the common
summary. -/
theorem elem_launchFits {ps : List ParamSpec} {L : Launch 𝕜} {G : ℕ} {block : Dim3} (hb : L.ntid = some block)
    (hbs : block.size = 256) (hG : L.nctaid = ⟨G, 1, 1⟩) (hG1 : G < 2 ^ 31)
    (hp : ∀ p ∈ ps, ∃ z : ℤ, MemRead.load L.param p.1 p.2.1 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ p.2.1.bits) :
    (elemSummary ps).LaunchFits block L := by
  refine ⟨hb, hbs, by rw [hG]; exact hG1, by rw [hG]; norm_num, by rw [hG]; norm_num, fun p h => Or.inl ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨z, h1, h2, h3⟩ := hp q hq
  exact paramOk h1 h2 h3

end Sol
