import Sol.TcK512.GemmInvE

/-! # The GEMM's thread step

A thread step of the GEMM's CTA keeps the invariant `GInv`: the thread moves one place on in the
trace and the CTA-local state changes as its instruction says. -/

set_option linter.unusedSectionVars false

namespace Sol.TcK512.GemmThreadE
open Sol.Tc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmPosE Sol.TcK512.GemmInvE
open Sol.TcK512.GemmPosG (Kd kdOf instrAt instrAt_of_mem stmtTagIsSeq frame_instr_mem)
open Sol.TcK512.GemmInvG (barsL cmsL waitsL cpaPos epiStart trCollB collsOK body_tag ph cm lw keyOf Latest bid0)
open Sol.Tc.Gemm (body flat)

/-! ## The start place -/

theorem subAt_le : ∀ (s : Stmt) (p : List Nat) (t : Stmt), subAt s p = some t → sizeOf t ≤ sizeOf s
  | s, [], t, h => by simp [subAt] at h; subst h; exact le_rfl
  | .skip, _ :: _, t, h => by simp [subAt] at h
  | .instr _, _ :: _, t, h => by simp [subAt] at h
  | .seq a b, 0 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .seq a b, 1 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .seq a b, (_ + 2) :: p, t, h => by simp [subAt] at h
  | .ite c a b, 1 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .ite c a b, 2 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .ite c a b, 0 :: p, t, h => by simp [subAt] at h
  | .ite c a b, (_ + 3) :: p, t, h => by simp [subAt] at h
  | .doWhile b c, 0 :: p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .doWhile b c, (_ + 1) :: p, t, h => by simp [subAt] at h

theorem subAt_lt : ∀ (s : Stmt) (i : Nat) (p : List Nat) (t : Stmt), subAt s (i :: p) = some t → sizeOf t < sizeOf s
  | .skip, _, _, t, h => by simp [subAt] at h
  | .instr _, _, _, t, h => by simp [subAt] at h
  | .seq a b, 0, p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .seq a b, 1, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .seq a b, _ + 2, p, t, h => by simp [subAt] at h
  | .ite c a b, 1, p, t, h => by
      simp only [subAt] at h; have := subAt_le a p t h; simp; omega
  | .ite c a b, 2, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .ite c a b, 0, p, t, h => by simp [subAt] at h
  | .ite c a b, _ + 3, p, t, h => by simp [subAt] at h
  | .doWhile b c, 0, p, t, h => by
      simp only [subAt] at h; have := subAt_le b p t h; simp; omega
  | .doWhile b c, _ + 1, p, t, h => by simp [subAt] at h

/-- Only place 0 stands for the whole body (checked on the table). -/
def startOK : Bool := allPlaces fun m k => k == 0 || frAt m k != [.sub []]

set_option maxRecDepth 100000 in
theorem startOK_c0 : (List.range' 0 1000).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_c1 : (List.range' 1000 1000).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_c2 : (List.range' 2000 1000).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_c3 : (List.range' 3000 1000).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_c4 : (List.range' 4000 1000).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_c5 : (List.range' 5000 511).all ((fun m k =>  k == 0 || frAt m k != [.sub []]) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem startOK_t : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => (fun m k =>  k == 0 || frAt m k != [.sub []]) m (kE + j)) = true := by decide +kernel

theorem startOK_ok : startOK = true := by
  unfold startOK allPlaces
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun k hk => ?_, startOK_t⟩
  have hk' := List.mem_range.mp hk
  have hN : kE = 5511 := rfl
  by_cases h0 : k < 1000
  · exact List.all_eq_true.mp startOK_c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 2000
  · exact List.all_eq_true.mp startOK_c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 3000
  · exact List.all_eq_true.mp startOK_c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 4000
  · exact List.all_eq_true.mp startOK_c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 5000
  · exact List.all_eq_true.mp startOK_c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp startOK_c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- A place whose continuation is the whole body is the start. -/
theorem gemmS_body {m : Nat} (hm : m < 16) {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hc : s.cont = [body]) : k = 0 := by
  have hk := gemmS_lt hm h (by rw [hc]; simp)
  have hf := pos_fr hm h hk
  rw [hc] at hf
  have hall := allPlaces_at startOK_ok (fun m k hk => by simp only [frAt_pre m hk]) hm hk
  rcases hfk : frAt m k with _ | ⟨f, _ | ⟨f2, r⟩⟩
  · rw [hfk] at hf; simp at hf
  · rw [hfk] at hf hall
    obtain ⟨s1, l', hd, _, hl⟩ := mapM_cons_some hf
    simp only [List.cons.injEq] at hl
    rw [← hl.1] at hd
    cases f with
    | sub p =>
      cases p with
      | nil => simpa using hall
      | cons i p => exact absurd (subAt_lt body i p body hd) (lt_irrefl _)
    | test p =>
      have := body_tag
      simp only [Frame.dec] at hd
      split at hd
      · cases hd
      · simp at hd
    | skip =>
      have := body_tag
      simp only [Frame.dec, Option.some.injEq] at hd
      rw [← hd] at this; simp [stmtTagIsSeq] at this
  · rw [hfk] at hf
    obtain ⟨_, l', _, hr, hl⟩ := mapM_cons_some hf
    obtain ⟨_, l'', _, _, hl'⟩ := mapM_cons_some hr
    simp only [List.cons.injEq] at hl
    rw [hl'] at hl; simp at hl


/-! ## Facts of the table -/

/-- Place by place: the commits, barriers and waits before it, and where the zero-fill lies. -/
def stepsOK : Bool := allPlaces fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))

set_option maxRecDepth 100000 in
theorem stepsOK_c0 : (List.range' 0 1000).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_c1 : (List.range' 1000 1000).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_c2 : (List.range' 2000 1000).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_c3 : (List.range' 3000 1000).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_c4 : (List.range' 4000 1000).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_c5 : (List.range' 5000 511).all ((fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepsOK_t : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => (fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))) m (kE + j)) = true := by decide +kernel

theorem stepsOK_ok : stepsOK = true := by
  unfold stepsOK allPlaces
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun k hk => ?_, stepsOK_t⟩
  have hk' := List.mem_range.mp hk
  have hN : kE = 5511 := rfl
  by_cases h0 : k < 1000
  · exact List.all_eq_true.mp stepsOK_c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 2000
  · exact List.all_eq_true.mp stepsOK_c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 3000
  · exact List.all_eq_true.mp stepsOK_c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 4000
  · exact List.all_eq_true.mp stepsOK_c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 5000
  · exact List.all_eq_true.mp stepsOK_c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp stepsOK_c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- A copy to a chunk that an earlier copy wrote comes in a later group, after a wait for the
earlier one's group. -/
def keysOK : Bool := cpaPos.all fun k => cpaPos.all fun q =>
  !(decide (q < k) && keyOf q == keyOf k) || (decide (cm q < cm k) && decide (cm q < lw k))

theorem keysOK_ok : keysOK = true := by decide +kernel

theorem step_at {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) :
    cm (k + 1) = cm k + (if kdAt m k = .commit then 1 else 0) ∧
    ph (k + 1) = ph k + (if kdAt m k = .bar then 1 else 0) ∧
    lw (k + 1) = (match kdAt m k with | .wait m => cm k - m | _ => lw k) ∧
    lw k ≤ cm k ∧ (kdAt m k = .stvsh → k < 312) := by
  have h := allPlaces_at stepsOK_ok (fun m k hk => by simp only [kdAt_pre' m hk]) hm hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun hs => h5.resolve_left (by simpa using hs)⟩

theorem places_at' {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) :
    (kdAt m k = .bar ↔ k ∈ barsL) ∧ (kdAt m k = .commit ↔ k ∈ cmsL) ∧ (kdAt m k = .cpa ↔ k ∈ cpaPos) ∧
    (∀ n, kdAt m k = .wait n → (k, n) ∈ waitsL) ∧ (kdAt m k = .stsh → epiStart ≤ k) := by
  have h := places_at hm hk
  simp only [beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun n hn => ?_, fun hs => ?_⟩
  · rw [hn] at h4; simpa using h4
  · rw [hs] at h5; simp at h5; exact h5.1

theorem keys_at {k q : Nat} (hk : k ∈ cpaPos) (hq : q ∈ cpaPos) (hlt : q < k) (hkey : keyOf q = keyOf k) :
    cm q < cm k ∧ cm q < lw k := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp keysOK_ok k hk) q hq
  simp only [hlt, hkey, decide_true, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem cpa_lt {q : Nat} (hq : q ∈ cpaPos) : 351 ≤ q ∧ q < kE := by
  simp only [cpaPos, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [kE]; omega

theorem latest_succ {q k : Nat} : Latest q (k + 1) ↔ Latest q k ∧ (k ∈ cpaPos → q < k → keyOf k ≠ keyOf q) := by
  constructor
  · intro h
    exact ⟨fun q' hq' h1 h2 => h q' hq' h1 (by omega), fun hk hlt => h k hk hlt (by omega)⟩
  · rintro ⟨h, hk⟩ q' hq' h1 h2
    rcases Nat.lt_or_ge q' k with h3 | h3
    · exact h q' hq' h1 h3
    · obtain rfl : q' = k := by omega
      exact hk hq' h1

theorem bar_mem {p : Nat} (hp : p < 12) : barsL.getD p 0 ∈ barsL := by
  interval_cases p <;> decide

/-- A structural step stands for no instruction. -/
theorem struct_info {m : Nat} (hm : m < 16) {k : Nat} {s : TSt} {st : Stmt} {rest : List Stmt} (h : gemmSV m k = some s)
    (hc : s.cont = st :: rest) (hst : ∀ gi, st ≠ .instr gi) : k < endV m ∧ kdAt m k = .other := by
  have hk := gemmS_lt hm h (by rw [hc]; simp)
  obtain ⟨c, hd, ht⟩ := pos_info hm h hk
  simp only [cdecode, Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp only at hc
  subst hc
  obtain ⟨fr, regs, ex⟩ := c
  simp only at hl ht
  cases fr with
  | nil => simp at hl
  | cons f k' =>
    obtain ⟨st', l', hst', _, hll⟩ := mapM_cons_some hl
    simp only [List.cons.injEq] at hll
    obtain ⟨rfl, _⟩ := hll
    refine ⟨hk, ?_⟩
    have htab : (tabAt m k).1 = (0, 0) := by
      rw [ht]; simp only [ginfo, hst']
      split
      · next gi heq => exact absurd (Option.some.inj heq) (hst gi)
      · rfl
    simp [kdAt, htab]

/-! ## The thread invariant -/

section T
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem tinv_mono {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    {S : Nat → Option TSt} {W_all : List SymGlobalWrite} {k : Nat} {ex ex' : SymGlobalWrite → Prop}
    {st : SThread 𝕜} (h : TInv L tid envV M₀ iexec dec S W_all k ex st) (hm : ∀ sw, ex sw → ex' sw) :
    TInv L tid envV M₀ iexec dec S W_all k ex' st := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s, h1, h2, h3, h4, h5, fun sw hsw a hr => (h6 sw hsw a hr).imp (hm sw) id⟩

/-! ## The GEMM's instructions: unguarded, plain or one of four collectives -/

def coll4 : Instr → Bool
  | .ldmatrix .. | .mmaSync .. | .bar .. | .shfl .. => true
  | _ => false

def instrsOK : Bool := (flat body).all fun gi => gi.guard.isNone && (okI gi.instr || coll4 gi.instr)

theorem instrsOK_ok : instrsOK = true := by decide +kernel

theorem exec_coll4 {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hc : coll4 i = true) : exec L tid i th sh ≠ .next th' sh' := by
  cases i <;> simp only [coll4] at hc <;> (try contradiction) <;> simp only [exec, ne_eq]
  all_goals (try (intro h; cases h))
  simp only [withInt]
  split <;> (try split) <;> simp

/-- A GEMM instruction that steps a thread is unguarded and plain. -/
theorem execG_ok {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hm : gi ∈ flat body) (h : execG L tid gi th sh = .next th' sh') :
    gi.guard = none ∧ okI gi.instr = true ∧ ∃ th₁, exec L tid gi.instr th sh = .next th₁ sh' ∧
      th' = { th₁ with wg := th₁.wg.note gi.instr } := by
  have hok := List.all_eq_true.mp instrsOK_ok gi hm
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true] at hok
  obtain ⟨hg, hk⟩ := hok
  simp only [execG, hg, execAccess] at h
  split_ifs at h
  split at h
  · next th₁ sh₁ he =>
    cases h
    rcases hk with hk | hk
    · exact ⟨hg, hk, th₁, he, rfl⟩
    · exact absurd he (exec_coll4 hk)
  · next o hne => cases o <;> simp_all

/-! ## What a plain instruction changes -/

theorem foldlM_write_loc (sp : Space) (l : List (Nat × Val 𝕜)) (b c : Nat) (w : Width) :
    ∀ (sh sh' : CTAShared 𝕜), l.foldlM (fun (sh : CTAShared 𝕜) (x : Nat × Val 𝕜) => sh.write sp (b + x.1 * c) w x.2) sh = some sh' →
      sh'.inflight = sh.inflight ∧ (sp ≠ .shared → sh'.shared = sh.shared) := by
  induction l with
  | nil => intro sh sh' h; simp at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | cons e l ih =>
    intro sh sh' h
    simp only [List.foldlM_cons] at h
    cases sp <;> simp only [CTAShared.write] at h <;>
      (try (cases h; done)) <;>
      (first
        | (obtain ⟨h1, h2⟩ := ih _ _ h; exact ⟨h1, fun hs => h2 hs⟩)
        | (obtain ⟨h1, h2⟩ := ih _ _ h; exact ⟨h1, fun hs => absurd rfl hs⟩)
        | skip)

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than `cp.async` and `commit_group` leave the copies in flight as they are. -/
theorem exec_inflight {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hc : kdOf i ≠ .cpa) (hm : kdOf i ≠ .commit) (h : exec L tid i th sh = .next th' sh') :
    sh'.inflight = sh.inflight := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi
    all_goals
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h2
      rename_i hf
      exact (foldlM_write_loc _ _ _ _ _ _ _ hf).1
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction)
    all_goals
      simp only [exec, withSome, Launch.spaceAt, CTAShared.write] at h
      (repeat' split at h) <;> (try (cases h; done))
      all_goals
        injection h with h1 h2
        rw [← h2]
        all_goals rfl
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case cpAsync => simp [kdOf] at hc
  case cpAsyncCommit => simp [kdOf] at hm
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals bars_tac

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than the shared stores leave shared memory as it is. -/
theorem exec_shared {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hv : kdOf i ≠ .stvsh) (hs : kdOf i ≠ .stsh) (h : exec L tid i th sh = .next th' sh') :
    sh'.shared = sh.shared := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try simp [kdOf] at hv)
    simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    injection h with h1 h2; subst h2
    rename_i hf
    exact (foldlM_write_loc _ _ _ _ _ _ _ hf).2 (by simp [Launch.spaceAt])
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction) <;> (try simp [kdOf] at hs)
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> bars_tac
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals bars_tac

theorem foldl_set_status {w : Width} : ∀ (l : List (Reg (.bits w) × Val 𝕜)) (th : Thread 𝕜),
    (l.foldl (fun (th : Thread 𝕜) (x : Reg (.bits w) × Val 𝕜) => th.set x.1 x.2) th).status = th.status
  | [], _ => rfl
  | x :: l, th => by rw [List.foldl_cons, foldl_set_status l]; rfl

theorem setOpt_status {τ : Ty} (t : Thread 𝕜) (o : Option (Reg τ)) (v : τ.Holds 𝕜) :
    (t.setOpt o v).status = t.status := by cases o <;> rfl

set_option hygiene false in
macro "st_tac" : tactic => `(tactic| (bars_tac <;> (try simp_all [Thread.next, foldl_set_status]) <;> (try simp_all [Thread.setInt, Thread.set]) <;> (try simp only [setOpt_status])))

set_option maxHeartbeats 4000000 in
/-- `okI`'s forms other than `ret` leave the thread's status as it is. -/
theorem exec_status {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hi : okI i = true) (hr : isRetI i = false) (h : exec L tid i th sh = .next th' sh') :
    th'.status = th.status := by
  cases i
  case stv sp t w a src =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi
    all_goals
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with h1 h2; subst h1; rfl
  case st sp _ _ _ _ =>
    cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> (try contradiction)
    all_goals
      simp only [exec, withSome, Launch.spaceAt, CTAShared.write] at h
      (repeat' split at h) <;> (try (cases h; done))
      all_goals
        injection h with h1 h2
        rw [← h1]; rfl
  case ret => simp [isRetI] at hr
  case ld sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> st_tac
  case ldv sp _ _ _ _ => cases sp <;> simp only [okI, Bool.false_eq_true] at hi <;> st_tac
  all_goals simp only [okI, Bool.false_eq_true] at hi
  all_goals (try contradiction)
  all_goals st_tac

end T

/-- Every place before the end has a statement to run (checked on the table). -/
def frOK : Bool := allPlaces fun m k => frAt m k != []

set_option maxRecDepth 100000 in
theorem frOK_c0 : (List.range' 0 1000).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_c1 : (List.range' 1000 1000).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_c2 : (List.range' 2000 1000).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_c3 : (List.range' 3000 1000).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_c4 : (List.range' 4000 1000).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_c5 : (List.range' 5000 511).all ((fun m k =>  frAt m k != []) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem frOK_t : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => (fun m k =>  frAt m k != []) m (kE + j)) = true := by decide +kernel

theorem frOK_ok : frOK = true := by
  unfold frOK allPlaces
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun k hk => ?_, frOK_t⟩
  have hk' := List.mem_range.mp hk
  have hN : kE = 5511 := rfl
  by_cases h0 : k < 1000
  · exact List.all_eq_true.mp frOK_c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 2000
  · exact List.all_eq_true.mp frOK_c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 3000
  · exact List.all_eq_true.mp frOK_c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 4000
  · exact List.all_eq_true.mp frOK_c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 5000
  · exact List.all_eq_true.mp frOK_c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp frOK_c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem gemmS_ne_nil {m : Nat} (hm : m < 16) {k : Nat} {s : TSt} (h : gemmSV m k = some s) (hk : k < endV m) : s.cont ≠ [] := by
  have hf := pos_fr hm h hk
  have hne := allPlaces_at frOK_ok (fun m k hk => by simp only [frAt_pre m hk]) hm hk
  intro hc
  rw [hc] at hf
  rcases hfk : frAt m k with _ | ⟨f, r⟩
  · simp [hfk] at hne
  · rw [hfk] at hf
    obtain ⟨_, _, _, _, hl⟩ := mapM_cons_some hf
    cases hl

theorem cm_mono {a b : Nat} (h : a ≤ b) : cm a ≤ cm b := by
  unfold cm
  induction cmsL with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    by_cases h1 : x < a
    · have h2 : x < b := by omega
      simp [h1, h2]; omega
    · by_cases h2 : x < b <;> simp [h1, h2] <;> omega

theorem okI_kd {i : Instr} (h : okI i = true) : kdOf i ≠ .bar ∧ kdOf i ≠ .ldm ∧ kdOf i ≠ .mma := by
  cases i <;> simp only [okI, kdOf] at * <;> (try split) <;> simp_all

theorem commit_kd {i : Instr} : isCommitI i = true ↔ kdOf i = .commit := by
  cases i <;> simp only [isCommitI, kdOf] <;> (try split) <;> simp_all

theorem kd_commit {i : Instr} (h : kdOf i = .commit) : i = .cpAsyncCommit := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

theorem kd_wait {i : Instr} {m : Nat} (h : kdOf i = .wait m) : i = .cpAsyncWait m := by
  cases i <;> simp only [kdOf] at h <;> (try split at h) <;> simp_all

theorem ret_of_isRet {i : Instr} (h : isRetI i = true) : i = .ret := by
  cases i <;> simp_all [isRetI]

section S
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A GEMM thread step: a structural one, which changes nothing but the continuation, or one plain
instruction. Either way the step is the same under any global memory. -/
theorem step_kinds {m : Nat} (hm : m < 16) {L : Launch 𝕜} {tid : Nat} {st st' : SThread 𝕜} {sh sh' : CTAShared 𝕜} {k : Nat} {s : TSt}
    (hs : gemmSV m k = some s) (hc : st.cont = s.cont) (h : sexec L tid st sh = some (.next st' sh')) :
    k < endV m ∧
    ((kdAt m k = .other ∧ st'.th = st.th ∧ sh' = sh ∧
        ∀ g : Mem 𝕜, sexec L tid st { sh with global := g } = some (.next st' { sh with global := g })) ∨
     (∃ gi rest th₁, st.cont = .instr gi :: rest ∧ st'.cont = rest ∧ kdAt m k = kdOf gi.instr ∧
        okI gi.instr = true ∧ exec L tid gi.instr st.th sh = .next th₁ sh' ∧
        st'.th = { th₁ with wg := th₁.wg.note gi.instr } ∧
        ∀ g : Mem 𝕜, ∃ sh₀, sexec L tid st { sh with global := g } = some (.next st' sh₀))) := by
  obtain ⟨th, cont⟩ := st
  simp only at hc
  rcases cont with _ | ⟨hd, rest⟩
  · simp [sexec] at h
  · cases hd with
    | instr gi =>
      obtain ⟨hk, -, hmem, hkd⟩ := head_info hm hs hc.symm
      obtain ⟨hcont, he, hnb⟩ := sexec_instr_cons h
      obtain ⟨hg, hok, th₁, hex, hth⟩ := execG_ok hmem he
      refine ⟨hk, .inr ⟨gi, rest, th₁, rfl, hcont, hkd, hok, hex, hth, fun g => ?_⟩⟩
      obtain ⟨sh₀, h₀⟩ := execG_indep hok he g
      refine ⟨sh₀, ?_⟩
      obtain ⟨th', cont'⟩ := st'
      simp only at hcont
      subst hcont
      unfold sexec
      simp only
      rw [h₀]
    | skip | seq _ _ | ite _ _ _ | doWhile _ _ =>
      obtain ⟨hk, hkd⟩ := struct_info hm hs hc.symm (fun gi h => by cases h)
      refine ⟨hk, .inl ⟨hkd, ?_⟩⟩
      simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun g => by simp [sexec]⟩


/-! ## The copy-group instructions -/

/-- `commit_group`'s effect on a copy in flight. -/
def commitF (tid g : Nat) (op : AsyncOp) : AsyncOp :=
  match op with
  | .asyncCopy s d n k t none => .asyncCopy s d n k t (if t = tid then some g else none)
  | op => op

theorem exec_commit {L : Launch 𝕜} {tid : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid .cpAsyncCommit th sh = .next th' sh') :
    sh'.inflight = sh.inflight.map (commitF tid th.cpGroups) := by
  simp only [exec, Outcome.next.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rfl

theorem exec_wait {L : Launch 𝕜} {tid m : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.cpAsyncWait m) th sh = .next th' sh') :
    ∀ op ∈ sh.inflight, ∀ s d n k g, op = .asyncCopy s d n k tid (some g) → ¬ g + m < th.cpGroups := by
  simp only [exec] at h
  split_ifs at h with hany
  intro op hop s d n k g hop' hlt
  apply hany
  rw [List.any_eq_true]
  exact ⟨op, hop, by subst hop'; simpa using hlt⟩

theorem commitF_self {src dst szs : Fin 128 → Nat → Nat} {δ : Fin 128 → Nat} {i : Fin 128} {q k : Nat}
    (hcm : cm (k + 1) = cm k + 1) (hq : cm q ≤ cm k) :
    commitF i.val (cm k + δ i) (opOf src dst szs δ i q k) = opOf src dst szs δ i q (k + 1) := by
  simp only [opOf, hcm]
  by_cases h : cm q < cm k
  · simp [commitF, h, show cm q < cm k + 1 by omega]
  · have : cm q = cm k := by omega
    simp [commitF, h, this]

theorem commitF_other {src dst szs : Fin 128 → Nat → Nat} {δ : Fin 128 → Nat} {i o : Fin 128} {q k g : Nat}
    (hne : o ≠ i) : commitF i.val g (opOf src dst szs δ o q k) = opOf src dst szs δ o q k := by
  have hv : o.val ≠ i.val := fun h => hne (Fin.ext h)
  simp only [opOf]
  split_ifs <;> simp [commitF, hv]

theorem ph_small {k : Nat} (hk : k ≤ 312) : ph k = 0 := by
  simp only [ph, barsL, List.filter_cons, List.filter_nil]
  have : ¬ (312 < k) := by omega
  simp [show ¬ (312 < k) from this, show ¬ (551 < k) by omega, show ¬ (1221 < k) by omega, show ¬ (1799 < k) by omega, show ¬ (2377 < k) by omega, show ¬ (2955 < k) by omega, show ¬ (3533 < k) by omega, show ¬ (4111 < k) by omega, show ¬ (4631 < k) by omega, show ¬ (5151 < k) by omega, show ¬ (5324 < k) by omega, show ¬ (5384 < k) by omega]

/-! ## The thread step -/

section Step
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst szs : Fin 128 → Nat → Nat} {mv : Fin 128 → Nat}
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmSV (mv i) k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decV (mv i) g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hcpa : ∀ (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt),
    TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k (fun _ => True) st → st.cont = .instr gi :: rest →
    kdOf gi.instr = .cpa → exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂ →
    sh₂.inflight = sh₁.inflight ++ [.asyncCopy (src i k) (dst i k) 16 (szs i k) i.val none])

include hinstr hdec hcpa in
/-- What one step of thread `i` at place `k` does: it lands at place `k + 1`, and the CTA-local
state changes only as the place's kind says. -/
theorem step_effects {i : Fin 128} (hm : mv i < 16) {k : Nat} {st t' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hT : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k (fun _ => True) st)
    (hrun : st.th.status = .running)
    (hshl : ∀ gi rest, st.cont = .instr gi :: rest → ShLoadAt L i.val (envV i) gi st.th sh)
    (hstep : sexec L i.val st sh = some (.next t' sh')) :
    k < endV (mv i) ∧
    TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) (k + 1) (fun _ => True) t' ∧
    kdAt (mv i) k ≠ .bar ∧
    t'.th.cpGroups = st.th.cpGroups + (if kdAt (mv i) k = .commit then 1 else 0) ∧
    (t'.th.status = .running ∨ (kE ≤ k + 1 ∧ t'.th.status = .exited)) ∧
    sh'.bars = sh.bars ∧
    (kdAt (mv i) k ≠ .stvsh → kdAt (mv i) k ≠ .stsh → sh'.shared = sh.shared) ∧
    (kdAt (mv i) k ≠ .cpa → kdAt (mv i) k ≠ .commit → sh'.inflight = sh.inflight) ∧
    (kdAt (mv i) k = .cpa → sh'.inflight = sh.inflight ++ [.asyncCopy (src i k) (dst i k) 16 (szs i k) i.val none]) ∧
    (kdAt (mv i) k = .commit → sh'.inflight = sh.inflight.map (commitF i.val st.th.cpGroups)) ∧
    (∀ m, kdAt (mv i) k = .wait m → ∀ op ∈ sh.inflight, ∀ s d n k' g,
      op = .asyncCopy s d n k' i.val (some g) → ¬ g + m < st.th.cpGroups) := by
  obtain ⟨s, hs, hcs, -⟩ := id hT
  obtain ⟨hk, hkind⟩ := step_kinds hm hs hcs hstep
  have hstep₀ : ∃ sh₀, sexec L i.val st { sh with global := M₀ } = some (.next t' sh₀) := by
    rcases hkind with ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, -, -, -, -, h⟩
    · exact ⟨_, h M₀⟩
    · exact h M₀
  obtain ⟨sh₀, h₀⟩ := hstep₀
  have hT' : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) (k + 1) (fun _ => True) t' := by
    obtain ⟨ops, hT2, -, -⟩ := tinv_step (L := L) (tid := i.val) (envV := envV i) (M₀ := M₀)
      (R_env := R_env i) (K := K) (iexec := iex) (dec := decV (mv i)) (S := gemmSV (mv i)) (W_all := W_all i)
      (hnext := gemmSV_next (mv i)) (hend := gemmSV_end hm) (hexc := gemmSV_exc hm) (hdec := hdec i) (hinstr := hinstr i)
      hT hrun (sh := { sh with global := M₀ }) (fun _ _ _ => rfl) hshl h₀
    exact tinv_mono hT2 (fun _ _ => trivial)
  refine ⟨hk, hT', ?_⟩
  rcases hkind with ⟨hkd, hth, hsh, -⟩ | ⟨gi, rest, th₁, hc, -, hkd, hok, hex, hth, -⟩
  · subst hsh
    rw [hkd]
    refine ⟨by decide, ?_, Or.inl (by rw [hth, hrun]), rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun m h => absurd h (by simp)⟩
    rw [hth]; simp
  · rw [hkd]
    obtain ⟨hnb, -, -⟩ := okI_kd hok
    have hcg := exec_cpGroups hok hex
    refine ⟨hnb, ?_, ?_, (exec_bars hok hex).1, fun h1 h2 => exec_shared hok h1 h2 hex,
      fun h1 h2 => exec_inflight hok h1 h2 hex, fun h1 => hcpa i k st sh th₁ sh' gi rest hT hc h1 hex,
      fun h1 => ?_, fun m h1 => ?_⟩
    · rw [hth]
      simp only [hcg]
      by_cases hcm : kdOf gi.instr = .commit
      · simp [hcm, commit_kd.mpr hcm]
      · have : isCommitI gi.instr = false := by
          cases h : isCommitI gi.instr
          · rfl
          · exact absurd (commit_kd.mp h) hcm
        simp [hcm, this]
    · by_cases hr : isRetI gi.instr = true
      · have hret : gi.instr = .ret := ret_of_isRet hr
        rw [hret] at hex
        obtain ⟨-, hst, -⟩ := exec_ret_effect hex
        right
        have hex' : t'.th.status = .exited := by rw [hth]; exact hst
        refine ⟨?_, hex'⟩
        obtain ⟨s', hs', -, -, -, hexit, -⟩ := hT'
        have hc' := gemmSV_exc hm _ _ hs' (hexit hex')
        by_contra hne
        exact gemmS_ne_nil hm hs' (by simp only [endV]; omega) hc'
      · left
        rw [hth]
        simp only
        rw [exec_status hok (by simpa using hr) hex, hrun]
    · have hgi : gi.instr = .cpAsyncCommit := kd_commit h1
      rw [hgi] at hex
      exact exec_commit hex
    · have hgi : gi.instr = .cpAsyncWait m := kd_wait h1
      rw [hgi] at hex
      exact exec_wait hex

include hinstr hdec hcpa in
/-- A thread step keeps the GEMM's CTA invariant: the thread moves one place on. -/
theorem thread_step {ths : Fin 128 → SThread 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    {i : Fin 128} {t' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hG : GInv L envV M₀ W_all src dst szs mv ths sh.toCTALocal ks δ p)
    (hrun : (ths i).th.status = .running)
    (hσ : ∃ k ex, TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k ex (ths i))
    (hshl : ∀ gi rest, (ths i).cont = .instr gi :: rest → ShLoadAt L i.val (envV i) gi (ths i).th sh)
    (hstep : sexec L i.val (ths i) sh = some (.next t' sh'))
    (hepi : EpiOK envV sh'.shared (upd ks i (ks i + 1))) :
    GInv L envV M₀ W_all src dst szs mv (upd ths i t') sh'.toCTALocal (upd ks i (ks i + 1)) δ p := by
  have hm := hG.var i
  have hT : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) (ks i) (fun _ => True) (ths i) := by
    rcases hG.pos i with ⟨hk0, hc⟩ | hT
    · obtain ⟨k', ex, hT'⟩ := hσ
      obtain ⟨s, hs, hcs, -⟩ := id hT'
      have : k' = 0 := gemmS_body hm hs (by rw [← hcs, hc])
      subst this
      rw [hk0]
      exact tinv_mono hT' (fun _ _ => trivial)
    · exact hT
  obtain ⟨hk, hT', hnb, hgrp, hst, hbars, hshd, hinf0, hinfC, hinfM, hwait⟩ :=
    step_effects hinstr hdec hcpa hm hT hrun hshl hstep
  obtain ⟨hcm, hph, hlw, hlwc, hstv⟩ := step_at hm hk
  obtain ⟨hpb, hpc, hpa, hpw, hps⟩ := places_at' hm hk
  set k := ks i with hkdef
  have hupd_i : ∀ {β : Type} (f : Fin 128 → β) (b : β), upd f i b i = b := fun f b => by simp [upd]
  have hupd_j : ∀ {β : Type} (f : Fin 128 → β) (b : β) (j : Fin 128), j ≠ i → upd f i b j = f j :=
    fun f b j hj => by simp [upd, hj]
  -- the status before and after
  have hnbar : t'.th.status ≠ .atBar bid0 := by rcases hst with h | ⟨-, h⟩ <;> rw [h] <;> simp
  -- the commits before the place, when it is not a commit
  have hcm_nc : kdAt (mv i) k ≠ .commit → cm (k + 1) = cm k := fun h => by simp [hcm, h]
  have hnc_cpa : kdAt (mv i) k = .cpa → kdAt (mv i) k ≠ .commit := fun h h' => by rw [h] at h'; cases h'
  refine ⟨hG.var, fun j => ?_, fun j => ?_, fun j => ?_, hG.ple, fun j => ?_, ⟨?_, fun w => ?_⟩, fun key hkey => ?_,
    fun op hop => ?_, fun hpre o q hq hqk hlat hnot => ?_, hepi⟩
  -- pos
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i]; exact .inr hT'
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.pos j
  -- le
  · by_cases hj : j = i
    · rw [hj, hupd_i]; omega
    · rw [hupd_j _ _ _ hj]; exact hG.le j
  -- grp
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i, hgrp, hG.grp, hcm, ← hkdef]
      split <;> omega
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.grp j
  -- stand
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i]
      rcases hG.stand i with ⟨hp, hle, -⟩ | ⟨-, -, h⟩
      · left
        refine ⟨by rw [hph, if_neg hnb]; simpa using hp, fun h8 => ?_, hst⟩
        have hle' := hle h8
        have hne : k ≠ barsL.getD p 0 := fun he => hnb (hpb.mpr (he ▸ bar_mem h8))
        rw [← hkdef] at hle'
        omega
      · rw [hrun] at h; cases h
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.stand j
  -- bars0: the count
  · show (sh'.bars (0, bid0)).count = none
    rw [hbars]; exact hG.bars0.1
  -- bars0: the warps
  · show w ∈ (sh'.bars (0, bid0)).warps ↔ _
    rw [hbars, hG.bars0.2 w]
    by_cases hw : i.val / 32 = w
    · constructor
      · rintro ⟨-, h⟩; exact absurd (h i hw) (by rw [hrun]; simp)
      · rintro ⟨-, h⟩; exact absurd (by have := h i hw; rwa [hupd_i] at this) hnbar
    · constructor
      · rintro ⟨hw4, h⟩
        refine ⟨hw4, fun j hj => ?_⟩
        rw [hupd_j _ _ _ (fun he => hw (he ▸ hj))]; exact h j hj
      · rintro ⟨hw4, h⟩
        refine ⟨hw4, fun j hj => ?_⟩
        have := h j hj
        rwa [hupd_j _ _ _ (fun he => hw (he ▸ hj))] at this
  -- barsO
  · show sh'.bars key = {}
    rw [hbars]; exact hG.barsO key hkey
  -- infl
  · -- an old copy of thread `i`, one place on, at a place that is not a commit
    have hpres : kdAt (mv i) k ≠ .commit → ∀ q, q ∈ cpaPos → q < k → Latest q k → (cm q < cm k → lw k ≤ cm q) →
        opOf src dst szs δ i q k ∈ sh.inflight →
        q < k + 1 ∧ opOf src dst szs δ i q (k + 1) = opOf src dst szs δ i q k ∧ Latest q (k + 1) ∧
          (cm q < cm (k + 1) → lw (k + 1) ≤ cm q) := by
      intro hC q hq hqk hlat hlwq hin
      have hcmk := hcm_nc hC
      refine ⟨by omega, by simp only [opOf, hcmk], latest_succ.mpr ⟨hlat, fun hkc hlt he => ?_⟩, ?_⟩
      · have := keys_at hkc hq hlt he.symm
        have := hlwq this.1
        omega
      · rw [hcmk]
        intro hlt
        rcases hkw : kdAt (mv i) k with _ | _ | _ | m | _ | _ | _ | _ | _ | _ <;> rw [hkw] at hlw <;>
          simp only at hlw <;> rw [hlw] <;> try exact hlwq hlt
        have hw := hwait m hkw _ hin (src i q) (dst i q) 16 (szs i q) (cm q + δ i) (by simp [opOf, hlt])
        rw [hG.grp i, ← hkdef] at hw
        omega
    by_cases hA : kdAt (mv i) k = .cpa
    · rw [hinfC hA] at hop
      rcases List.mem_append.mp hop with hop | hop
      · obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op hop
        by_cases ho : o = i
        · rw [ho] at hop hqk hlat hlwq ⊢
          obtain ⟨h1, h2, h3, h4⟩ := hpres (hnc_cpa hA) q hq hqk hlat hlwq hop
          exact ⟨i, q, hq, by rw [hupd_i]; exact h1, by rw [hupd_i, h2], by rw [hupd_i]; exact h3,
            by rw [hupd_i]; exact h4⟩
        · exact ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, by rw [hupd_j _ _ _ ho],
            by rw [hupd_j _ _ _ ho]; exact hlat, by rw [hupd_j _ _ _ ho]; exact hlwq⟩
      · simp only [List.mem_singleton] at hop
        subst hop
        refine ⟨i, k, hpa.mp hA, by rw [hupd_i]; omega, ?_, ?_, ?_⟩
        · rw [hupd_i]; simp [opOf, hcm_nc (hnc_cpa hA)]
        · rw [hupd_i]; intro q' _ h1 h2; omega
        · rw [hupd_i, hcm_nc (hnc_cpa hA)]; intro h; omega
    by_cases hC : kdAt (mv i) k = .commit
    · rw [hinfM hC] at hop
      obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
      obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op0 hop0
      have hcm1 : cm (k + 1) = cm k + 1 := by simp [hcm, hC]
      have hlw1 : lw (k + 1) = lw k := by rw [hlw, hC]
      by_cases ho : o = i
      · rw [ho] at hqk hlat hlwq ⊢
        have hle : cm q ≤ cm k := cm_mono (by omega)
        refine ⟨i, q, hq, by rw [hupd_i]; omega, ?_, ?_, ?_⟩
        · rw [hupd_i, hG.grp i, commitF_self hcm1 hle]
        · rw [hupd_i]
          exact latest_succ.mpr ⟨hlat, fun hkc => absurd (hpa.mpr hkc) (by rw [hC]; decide)⟩
        · rw [hupd_i, hlw1, hcm1]
          intro hlt
          by_cases h : cm q < cm k
          · exact hlwq h
          · omega
      · refine ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, ?_, by rw [hupd_j _ _ _ ho]; exact hlat,
          by rw [hupd_j _ _ _ ho]; exact hlwq⟩
        rw [hupd_j _ _ _ ho, commitF_other ho]
    · rw [hinf0 hA hC] at hop
      obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op hop
      by_cases ho : o = i
      · rw [ho] at hop hqk hlat hlwq ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hpres hC q hq hqk hlat hlwq hop
        exact ⟨i, q, hq, by rw [hupd_i]; exact h1, by rw [hupd_i, h2], by rw [hupd_i]; exact h3,
          by rw [hupd_i]; exact h4⟩
      · exact ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, by rw [hupd_j _ _ _ ho],
          by rw [hupd_j _ _ _ ho]; exact hlat, by rw [hupd_j _ _ _ ho]; exact hlwq⟩
  -- cells
  · have hpre' : ∀ j, ks j < epiStart := fun j => by
      have := hpre j
      by_cases hj : j = i
      · rw [hj, hupd_i] at this; rw [hj]; omega
      · rwa [hupd_j _ _ _ hj] at this
    have hki := hpre i
    rw [hupd_i] at hki
    have hS : kdAt (mv i) k ≠ .stsh := fun h => by have := hps h; omega
    have hV : kdAt (mv i) k ≠ .stvsh := by
      intro h
      have h312 := hstv h
      have hp0 : p = 0 := by
        rcases hG.stand i with ⟨hp, -, -⟩ | ⟨-, -, h'⟩
        · rw [← hp]; exact ph_small (by omega)
        · rw [hrun] at h'; cases h'
      have hq351 := (cpa_lt hq).1
      by_cases ho : o = i
      · rw [ho, hupd_i] at hqk; omega
      · rw [hupd_j _ _ _ ho] at hqk
        rcases hG.stand o with ⟨-, hle, -⟩ | ⟨-, he, -⟩
        · have := hle (by omega); rw [hp0] at this; simp [barsL] at this; omega
        · rw [hp0] at he; simp [barsL] at he; omega
    show ChunkHolds M₀ sh'.shared _ _ _
    rw [hshd hV hS]
    by_cases ho : o = i
    · rw [ho, hupd_i] at hqk hlat hnot
      rw [ho]
      by_cases hqe : q = k
      · exfalso
        rw [hqe] at hq hnot
        have hA := hpa.mpr hq
        apply hnot
        show _ ∈ sh'.inflight
        rw [hinfC hA]
        simp [opOf, hcm_nc (hnc_cpa hA)]
      · have hqk' : q < k := by omega
        have hlat0 : Latest q k := (latest_succ.mp hlat).1
        have hnot0 : opOf src dst szs δ i q k ∉ sh.inflight := by
          intro hin
          apply hnot
          show _ ∈ sh'.inflight
          by_cases hA : kdAt (mv i) k = .cpa
          · rw [hinfC hA]
            have : opOf src dst szs δ i q (k + 1) = opOf src dst szs δ i q k := by
              simp only [opOf, hcm_nc (hnc_cpa hA)]
            rw [this]; exact List.mem_append_left _ hin
          by_cases hC : kdAt (mv i) k = .commit
          · rw [hinfM hC, hG.grp i]
            have hcm1 : cm (k + 1) = cm k + 1 := by simp [hcm, hC]
            rw [← commitF_self hcm1 (cm_mono (by omega))]
            exact List.mem_map_of_mem hin
          · rw [hinf0 hA hC]
            have : opOf src dst szs δ i q (k + 1) = opOf src dst szs δ i q k := by
              simp only [opOf, hcm_nc hC]
            rw [this]; exact hin
        exact hG.cells hpre' i q hq hqk' hlat0 hnot0
    · rw [hupd_j _ _ _ ho] at hqk hlat hnot
      have hnot0 : opOf src dst szs δ o q (ks o) ∉ sh.inflight := by
        intro hin
        apply hnot
        show _ ∈ sh'.inflight
        by_cases hA : kdAt (mv i) k = .cpa
        · rw [hinfC hA]; exact List.mem_append_left _ hin
        by_cases hC : kdAt (mv i) k = .commit
        · rw [hinfM hC, ← commitF_other (i := i) (g := (ths i).th.cpGroups) ho]
          exact List.mem_map_of_mem hin
        · rw [hinf0 hA hC]; exact hin
      exact hG.cells hpre' o q hq hqk hlat hnot0

end Step
end S
end Sol.TcK512.GemmThreadE
