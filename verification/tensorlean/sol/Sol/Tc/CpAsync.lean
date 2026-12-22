import PtxSem.Semantics.WarpStep
open PtxSem.Semantics

/-! `cp.async` (Ampere's asynchronous global-to-shared copy) on TensorLean's concrete semantics: the
thread steps of `cp.async.cg.shared.global [d], [s], 16, src-size` (issue), `cp.async.commit_group`
and `cp.async.wait_group n`, and the CTA's completion of a copy (`performAsync`). The last lemma
says what the GEMM kernel's copies need: a completed 16-byte copy of eight bf16 cells puts the eight
cells at the destination, readable by a 16-bit shared load (as `ldmatrix` reads them). -/
namespace Sol.Tc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Issue: the copy joins the CTA's in-flight operations, not yet in a group. -/
theorem exec_cpAsync16 (L : Launch 𝕜) (tid : Nat) (d : Address B32) (s : Address B64) (o : Operand B32)
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (p dst src : Nat) (z : ℤ)
    (hd : th.addr? d = some p) (hc : L.sharedCell tid false p = some dst) (hs : th.addr? s = some src)
    (ho : (th.eval o).bits? .w32 = some z) (hz : z.toNat ≤ 16) (hda : dst % 16 = 0) (hsa : src % 16 = 0)
    (hmb : sh.mbarIn dst 16 = false) :
    exec L tid (.cpAsync d s 16 (some o)) th sh =
      .next th.next { sh with inflight := sh.inflight ++ [.asyncCopy src dst 16 z.toNat tid none] } := by
  have hz' : ¬ (16 < z.toNat) := by omega
  simp only [exec, withAddr, withSome, hd, withCell, hc, hs, withInt, ho, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_true, true_or, not_true_eq_false, ↓reduceIte, hda, hsa, Nat.zero_mod, ne_eq,
    or_self, hz', hmb, Bool.false_eq_true]

/-- Commit: the thread's uncommitted copies become its group number `cpGroups`. -/
theorem exec_cpAsyncCommit (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) (sh : CTAShared 𝕜) :
    exec L tid .cpAsyncCommit th sh =
      .next { th.next with cpGroups := th.cpGroups + 1 } { sh with inflight := sh.inflight.map fun op =>
        match op with
        | .asyncCopy s d n k t none => .asyncCopy s d n k t (if t = tid then some th.cpGroups else none)
        | op => op } := rfl

/-- Wait: `cp.async.wait_group n` steps only once none of the thread's committed copies older than its
`n` newest groups is in flight; it changes nothing else. -/
theorem exec_cpAsyncWait (L : Launch 𝕜) (tid n : Nat) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜)
    (h : exec L tid (.cpAsyncWait n) th sh = .next th' sh') :
    th' = th.next ∧ sh' = sh ∧
      ∀ src dst size k g, .asyncCopy src dst size k tid (some g) ∈ sh.inflight → th.cpGroups ≤ g + n := by
  simp only [exec] at h
  split at h
  · cases h
  · rename_i hany
    cases h
    refine ⟨rfl, rfl, fun src dst size k g hm => ?_⟩
    by_contra hlt
    apply hany
    rw [List.any_eq_true]
    exact ⟨_, hm, by simp; omega⟩

/-- Completion: the copy's bytes land in shared memory (the rest of `size` zero-filled). -/
theorem performAsync_asyncCopy (src dst size n t : Nat) (g : Option Nat) (regs : Nat → Option (RegFile 𝕜))
    (sh : CTAShared 𝕜) :
    performAsync (.asyncCopy src dst size n t g) regs sh =
      .ok ([], { sh with shared := (sh.shared.copy dst sh.global src n).zero (dst + n) (size - n) }) := rfl

/-! ## A completed copy, read back -/

theorem bytes_pos (w : Width) : 0 < w.bytes := by cases w <;> decide

/-- One step of `Mem.clear`. -/
def clearStep (a n : Nat) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  match m.rd (a + k - 7) with
  | some c => if Mem.overlaps (a + k - 7) c.w a n then m.wr (a + k - 7) none else m
  | none => m

theorem clear_eq (m : Mem 𝕜) (a n : Nat) : m.clear a n = (List.range (n + 7)).foldl (clearStep a n) m := rfl

/-- Clearing never adds a cell. -/
theorem clear_none (a n z : Nat) : ∀ (ks : List Nat) (m : Mem 𝕜), m.rd z = none →
    (ks.foldl (clearStep a n) m).rd z = none
  | [], _, h => h
  | k :: ks, m, h => by
    simp only [List.foldl_cons]
    apply clear_none a n z ks
    unfold clearStep
    split
    · split
      · by_cases hz : a + k - 7 = z
        · subst hz; exact Mem.rd_wr_eq _ _ _
        · rw [Mem.rd_wr_ne _ _ hz]; exact h
      · exact h
    · exact h

/-- Clearing keeps a cell that does not overlap the cleared range. -/
theorem clear_keep (a n z : Nat) (c : Cell 𝕜) (hno : Mem.overlaps z c.w a n = false) :
    ∀ (ks : List Nat) (m : Mem 𝕜), m.rd z = some c → (ks.foldl (clearStep a n) m).rd z = some c
  | [], _, h => h
  | k :: ks, m, h => by
    simp only [List.foldl_cons]
    apply clear_keep a n z c hno ks
    unfold clearStep
    split
    · rename_i c' hc'
      split
      · rename_i hov
        by_cases hz : a + k - 7 = z
        · subst hz; rw [h] at hc'; cases hc'; rw [hno] at hov; cases hov
        · rw [Mem.rd_wr_ne _ _ hz]; exact h
      · exact h
    · exact h

theorem foldl_at {α β : Type} (f : β → α → β) (l : List α) (i : Nat) (hi : i < l.length) (b : β) :
    l.foldl f b = (l.drop (i + 1)).foldl f (f ((l.take i).foldl f b) l[i]) := by
  conv => lhs; rw [← List.take_append_drop i l, ← List.getElem_cons_drop_succ_eq_drop hi]
  rw [List.foldl_append, List.foldl_cons]

theorem mem_drop_range {n j k : Nat} (h : k ∈ (List.range n).drop (j + 1)) : j < k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_drop, List.getElem_range]
  omega

/-- A cleared range holds no cell. -/
theorem clear_in (m : Mem 𝕜) (a n z : Nat) (h1 : a ≤ z) (h2 : z < a + n) : (m.clear a n).rd z = none := by
  rw [clear_eq]
  have hk : z - a + 7 < (List.range (n + 7)).length := by simp; omega
  rw [foldl_at _ _ _ hk]
  apply clear_none
  simp only [List.getElem_range]
  unfold clearStep
  rw [show a + (z - a + 7) - 7 = z by omega]
  split
  next c hc =>
    have hb := bytes_pos c.w
    have : Mem.overlaps z c.w a n = true := by
      unfold Mem.overlaps
      exact decide_eq_true ⟨by omega, by omega⟩
    rw [this]; simp only [↓reduceIte]; exact Mem.rd_wr_eq _ _ _
  next hc => exact hc

/-- One step of `Mem.copy`. -/
def copyStep (d s n : Nat) (src : Mem 𝕜) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  match src.rd (s + k) with
  | some c => if k + c.w.bytes ≤ n then m.wr (d + k) (some c) else m
  | none => m

theorem copy_eq (dst : Mem 𝕜) (d : Nat) (src : Mem 𝕜) (s n : Nat) :
    dst.copy d src s n = (List.range n).foldl (copyStep d s n src) (dst.clear d n) := rfl

/-- Copy steps at other places keep a cell. -/
theorem copy_keep (d s n j : Nat) (src : Mem 𝕜) (c : Option (Cell 𝕜)) :
    ∀ (ks : List Nat) (m : Mem 𝕜), (∀ k ∈ ks, k ≠ j) → m.rd (d + j) = c →
      (ks.foldl (copyStep d s n src) m).rd (d + j) = c
  | [], _, _, h => h
  | k :: ks, m, hk, h => by
    simp only [List.foldl_cons]
    apply copy_keep d s n j src c ks _ (fun k' hk' => hk k' (by simp [hk']))
    unfold copyStep
    split
    · split
      · rw [Mem.rd_wr_ne (a := d + k) (b := d + j) _ _ (by intro heq; exact hk k (by simp) (Nat.add_left_cancel heq))]; exact h
      · exact h
    · exact h

/-- A copied cell is at its place. -/
theorem copy_rd (dst : Mem 𝕜) (d : Nat) (src : Mem 𝕜) (s n j : Nat) (c : Cell 𝕜)
    (hj : src.rd (s + j) = some c) (hfit : j + c.w.bytes ≤ n) :
    (dst.copy d src s n).rd (d + j) = some c := by
  rw [copy_eq]
  have hjn : j < n := by have := bytes_pos c.w; omega
  have hjl : j < (List.range n).length := by simp; omega
  rw [foldl_at _ _ _ hjl]
  apply copy_keep d s n j src (some c)
  · intro k hk; have := mem_drop_range hk; omega
  · simp only [List.getElem_range]; unfold copyStep; rw [hj]; simp only [hfit, ↓reduceIte]
    exact Mem.rd_wr_eq _ _ _

/-- A completed 16-byte `cp.async` of eight 16-bit cells (`srcSize` 16): a 16-bit shared load at the
destination's element `i` reads the source's cell `i`. -/
theorem asyncCopy16_load (sh : CTAShared 𝕜) (src dst : Nat) (v : Nat → Val 𝕜)
    (hv : ∀ i, i < 8 → sh.global.rd (src + 2 * i) = some ⟨.w16, v i⟩) (i : Nat) (hi : i < 8) :
    ((sh.shared.copy dst sh.global src 16).zero (dst + 16) (16 - 16)).load (dst + 2 * i) .w16 = some (v i) := by
  have hc := copy_rd sh.shared dst sh.global src 16 (2 * i) ⟨.w16, v i⟩ (hv i hi) (by simp [Width.bytes]; omega)
  have hz : ((sh.shared.copy dst sh.global src 16).zero (dst + 16) 0).rd (dst + 2 * i) = some ⟨.w16, v i⟩ := by
    unfold Mem.zero
    simp only [List.range_zero, List.foldl_nil]
    rw [clear_eq]
    apply clear_keep _ _ _ _ _ _ _ hc
    unfold Mem.overlaps; simp [Width.bytes]; omega
  show MemRead.load _ _ _ = _
  unfold MemRead.load MemRead.cellAt?
  simp [Nat.sub_self, hz]

end Sol.Tc
