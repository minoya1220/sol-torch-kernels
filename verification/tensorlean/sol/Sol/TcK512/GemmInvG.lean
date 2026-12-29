import Sol.TcK512.GemmPosG
import Sol.Tc.CtaTr
import Sol.Tc.ExecIndep

/-! # The GEMM's CTA invariant

`GInv` says where the 128 threads of the GEMM's CTA stand and what the CTA-local state holds, by
each thread's place `ks i` in the trace:

* each thread is at its place (`TInv`, or the start), its copy-group count the commits before its
  place plus a fixed offset;
* the threads stand in one barrier phase: all between the same two barriers, or arrived at the
  next one and waiting, and the barrier's round lists the warps that arrived;
* every copy in flight is one a thread issued before its place, the latest to its 16-byte chunk,
  in a group not yet waited for;
* until the epilogue, a chunk whose latest copy is done holds the global data the copy read;
* each epilogue store a thread has made left its 64-bit cell, with the value the valuation gives
  the store (`EpiOK`).

The places of each kind (barriers, commits, waits, copies) are the trace's, checked against the
kernel-checked table (`placesOK`). -/

set_option linter.unusedSectionVars false

namespace Sol.TcK512.GemmInvG
open Sol.Tc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
open Sol.Tc.Gemm (body flat)

/-! ## The places of each kind -/

/-- The trace's barriers. -/
def barsL : List Nat := [312, 551, 1221, 1799, 2377, 2955, 3533, 4111, 4631, 5151, 5324, 5384]
/-- The trace's `cp.async.commit_group`s. -/
def cmsL : List Nat := [381, 511, 877, 1455, 2033, 2611, 3189, 3767, 4287, 4807]
/-- The trace's `cp.async.wait_group n`s, with `n`. -/
def waitsL : List (Nat × Nat) := [(549, 1), (1219, 1), (1797, 1), (2375, 1), (2953, 1), (3531, 1), (4109, 1), (4629, 1), (5149, 1), (5322, 0)]
/-- The trace's `cp.async`s: tile 0, tile 1, then the loop's tiles 2 and 3. -/
def cpaPos : List Nat := [351, 355, 359, 363, 367, 371, 375, 378, 481, 485, 489, 493, 497, 501, 505, 509, 846, 850, 854, 858, 864, 868, 872, 875, 1424, 1428, 1432, 1436, 1442, 1446, 1450, 1453, 2002, 2006, 2010, 2014, 2020, 2024, 2028, 2031, 2580, 2584, 2588, 2592, 2598, 2602, 2606, 2609, 3158, 3162, 3166, 3170, 3176, 3180, 3184, 3187, 3736, 3740, 3744, 3748, 3754, 3758, 3762, 3765]
/-- The epilogue's first shared store. -/
def epiStart : Nat := 5352
/-- The trace's last place. -/
def endPos : Nat := 5588

/-- `body` is a sequence. -/
def _root_.Sol.TcK512.GemmPosG.stmtTagIsSeq : Stmt → Bool
  | .seq _ _ => true
  | _ => false

/-- The places check against the kernel-checked table. -/
def placesOK : Bool :=
  (List.range 5588).all fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))

set_option maxRecDepth 100000 in
theorem placesOK_c0 : (List.range' 0 1000).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c1 : (List.range' 1000 1000).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c2 : (List.range' 2000 1000).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c3 : (List.range' 3000 1000).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c4 : (List.range' 4000 1000).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c5 : (List.range' 5000 588).all (fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

theorem placesOK_ok : placesOK = true := by
  unfold placesOK
  refine List.all_eq_true.mpr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  by_cases h0 : k < 1000
  · exact List.all_eq_true.mp placesOK_c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 2000
  · exact List.all_eq_true.mp placesOK_c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 3000
  · exact List.all_eq_true.mp placesOK_c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 4000
  · exact List.all_eq_true.mp placesOK_c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 5000
  · exact List.all_eq_true.mp placesOK_c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp placesOK_c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- The warp collectives the CTA proof handles (`TrCollOK`), as a check. -/
def trCollB : Instr → Bool
  | .ldmatrix tr ds _ => !tr && ds.length == 4
  | .mmaSync sp ty d _ _ _ f => decide (sp = .m16n8k16) && decide (ty = .bf16) && !f && d.length == 4
  | .bar sy _ _ => sy
  | .shfl .idx _ none _ (.imm b) (.imm c) (.imm z) => decide (b = 0) && decide (c = 31) && decide (z % 2 ^ 32 = 2 ^ 32 - 1)
  | _ => false

theorem trCollOK_of {i : Instr} (h : trCollB i = true) : TrCollOK i := by
  unfold trCollB at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact .inl ⟨h.1, h.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    exact .inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact .inl h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hz⟩ := h
    exact .inr ⟨_, _, _, rfl, hz⟩
  · cases h

/-- Every warp collective of the body is one the CTA proof handles. -/
def collsOK : Bool := (flat body).all fun g => !(g.instr.collective?.isSome) || trCollB g.instr

theorem collsOK_ok : collsOK = true := by decide +kernel

theorem body_tag : Sol.TcK512.GemmPosG.stmtTagIsSeq body = true := by decide +kernel

/-- Barriers before place `k`: its phase. -/
def ph (k : Nat) : Nat := (barsL.filter (· < k)).length
/-- Commits before place `k`. -/
def cm (k : Nat) : Nat := (cmsL.filter (· < k)).length
/-- After the last wait before `k` (by `m`), the groups below `cm w - m` are done. -/
def lw (k : Nat) : Nat :=
  match (waitsL.filter (·.1 < k)).getLast? with
  | some (w, m) => cm w - m
  | none => 0

/-- A copy's 16-byte chunk: its stage and its index among the tile's eight copies. -/
def keyOf (q : Nat) : Nat × Nat :=
  let i := cpaPos.idxOf q
  (i / 8 % 3, i % 8)

/-- The copy at `q` is the latest to its chunk before place `k`. -/
def Latest (q k : Nat) : Prop := ∀ q' ∈ cpaPos, q < q' → q' < k → keyOf q' ≠ keyOf q

/-! ## The invariant -/

section Inv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The GEMM's barrier: `bar.sync 0`. -/
def bid0 : BarId := ⟨0, by decide⟩

variable (L : Launch 𝕜) (envV : Fin 128 → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
  (W_all : Fin 128 → List SymGlobalWrite) (src dst : Fin 128 → Nat → Nat)

/-- Thread `i` is at place `k` of the trace: its start, or as `TInv` says. -/
def AtPos (i : Fin 128) (k : Nat) (st : SThread 𝕜) : Prop :=
  (k = 0 ∧ st.cont = [body]) ∨ TInv L i.val (envV i) M₀ iex decAllG gemmS (W_all i) k (fun _ => True) st

/-- Where a thread stands in phase `p` (after `p` barriers): between barriers `p - 1` and `p`, or
arrived at barrier `p` and waiting there. -/
def Stand (p k : Nat) (st : Status) : Prop :=
  (ph k = p ∧ (p < 12 → k ≤ barsL.getD p 0) ∧ (st = .running ∨ (k = endPos ∧ st = .exited))) ∨
  (p < 12 ∧ k = barsL.getD p 0 + 1 ∧ st = .atBar bid0)

/-- The copy that thread `o` issued at place `q`, as it stands when the thread is at place `k`:
committed once a commit lies between, in group `cm q` plus the thread's offset. -/
def opOf (δ : Fin 128 → Nat) (o : Fin 128) (q k : Nat) : AsyncOp :=
  .asyncCopy (src o q) (dst o q) 16 16 o.val (if cm q < cm k then some (cm q + δ o) else none)

/-- The 16-byte chunk at `d` of shared memory holds the eight 16-bit values at `s` in the launch's
global memory. -/
def ChunkHolds (sh : Mem 𝕜) (d s : Nat) : Prop :=
  ∀ c : Nat, c < 8 → sh.load (d + 2 * c) .w16 = M₀.load (s + 2 * c) .w16

/-- The site of the instruction at place `q`. -/
def stSite (q : Nat) : Nat := (tabAt q).1.1 - 1

/-- The epilogue store at site `s` of a thread valued by `E` left its cell in `sh`: a 64-bit cell at
the store's address, no cell starting inside it, no 128-bit pair cell 8 bytes below it when it is
the upper half of a 16-byte block (a later store there would split it), and the value the
valuation gives the stored operand. -/
def StCell (E : Var → Option (Val 𝕜)) (sh : Mem 𝕜) (s : Nat) : Prop :=
  ∃ (a : Nat) (v : Val 𝕜), E (.warpValue s 3 1) = some (.int a) ∧ sh.rd a = some ⟨.w64, v⟩ ∧
    (∀ k : Nat, 0 < k → k < 8 → sh.rd (a + k) = none) ∧
    (a % 16 = 8 → ∀ lo hi, sh.rd (a - 8) ≠ some ⟨.w128, .pair lo hi⟩) ∧
    ∀ u, E (.warpValue s 3 0) = some u → Val.Agree .w64 u v ∧ u.IntFits .w64

/-- Every epilogue store each thread has made left its cell. -/
def EpiOK (sh : Mem 𝕜) (ks : Fin 128 → Nat) : Prop :=
  ∀ (o : Fin 128) (q : Nat), kdAt q = .stsh → q < ks o → StCell (envV o) sh (stSite q)

/-- The CTA invariant at places `ks`, copy-group offsets `δ` and phase `p`. -/
structure GInv (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) (ks : Fin 128 → Nat) (δ : Fin 128 → Nat)
    (p : Nat) : Prop where
  pos : ∀ i, AtPos L envV M₀ W_all i (ks i) (ths i)
  le : ∀ i, ks i ≤ endPos
  grp : ∀ i, (ths i).th.cpGroups = cm (ks i) + δ i
  ple : p ≤ 12
  stand : ∀ i, Stand p (ks i) (ths i).th.status
  bars0 : (loc.bars (0, bid0)).count = none ∧ ∀ w, w ∈ (loc.bars (0, bid0)).warps ↔
    (w < 4 ∧ ∀ i : Fin 128, i.val / 32 = w → (ths i).th.status = .atBar bid0)
  barsO : ∀ key, key ≠ (0, bid0) → loc.bars key = {}
  infl : ∀ op ∈ loc.inflight, ∃ (o : Fin 128) (q : Nat), q ∈ cpaPos ∧ q < ks o ∧
    op = opOf src dst δ o q (ks o) ∧ Latest q (ks o) ∧ (cm q < cm (ks o) → lw (ks o) ≤ cm q)
  cells : (∀ i, ks i < epiStart) → ∀ (o : Fin 128) (q : Nat), q ∈ cpaPos → q < ks o → Latest q (ks o) →
    opOf src dst δ o q (ks o) ∉ loc.inflight → ChunkHolds M₀ loc.shared (dst o q) (src o q)
  epi : EpiOK envV loc.shared ks

/-- The CTA invariant. -/
def PInv (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) : Prop :=
  ∃ ks δ p, GInv L envV M₀ W_all src dst ths loc ks δ p

/-- At launch: every thread at the start, nothing in flight, no barrier round. -/
theorem init_cta (ths : Fin 128 → SThread 𝕜) (h : ∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) :
    PInv L envV M₀ W_all src dst ths { shared := Mem.empty, mbar := fun _ => none } := by
  refine ⟨fun _ => 0, fun i => (ths i).th.cpGroups, 0, ⟨fun i => .inl ⟨rfl, (h i).1⟩, fun _ => by decide,
    fun i => by simp [cm, cmsL], by decide, fun i => .inl ⟨by decide, fun _ => by decide, .inl (h i).2⟩,
    ⟨rfl, fun w => ?_⟩, fun _ _ => rfl, fun op hop => by simp at hop, fun _ o q _ hq => absurd hq (by omega),
    fun o q _ hq => absurd hq (by omega)⟩⟩
  simp only [List.not_mem_nil, false_iff, not_and]
  intro hw hall
  have h0 := hall ⟨w * 32, by omega⟩ (by simp)
  rw [(h _).2] at h0
  cases h0

/-- A thread at a place whose head is an instruction: the instruction is the body's. -/
theorem atPos_head {i : Fin 128} {k : Nat} {st : SThread 𝕜} {gi : GInstr} {rest : List Stmt}
    (h : AtPos L envV M₀ W_all i k st) (hc : st.cont = .instr gi :: rest) :
    gi ∈ flat body ∧ ∃ s, gemmS k = some s ∧ s.cont = st.cont := by
  rcases h with ⟨_, h0⟩ | ⟨s, hs, hcont, _⟩
  · rw [hc] at h0
    have hb : body = .instr gi := (List.cons.inj h0).1.symm
    have := body_tag
    rw [hb] at this
    cases this
  · rw [hcont] at hc
    exact ⟨(head_info hs hc).2.2.1, s, hs, hcont.symm⟩

theorem cta_coll {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInv L envV M₀ W_all src dst ths loc)
    (i : Fin 128) (g : GInstr) (k : List Stmt) (hc : (ths i).cont = .instr g :: k)
    (hcol : g.instr.collective?.isSome = true) : TrCollOK g.instr := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hmem := (atPos_head L envV M₀ W_all (hG.pos i) hc).1
  have := List.all_eq_true.mp collsOK_ok g hmem
  simp only [hcol, Bool.not_true, Bool.false_or] at this
  exact trCollOK_of this

theorem cta_uniq {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInv L envV M₀ W_all src dst ths loc)
    (i j : Fin 128) (g : GInstr) (k : List Stmt) (g' : GInstr) (k' : List Stmt)
    (hc : (ths i).cont = .instr g :: k) (hc' : (ths j).cont = .instr g' :: k') (hs : g.site = g'.site) :
    g = g' := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have h1 := instrAt_of_mem (atPos_head L envV M₀ W_all (hG.pos i) hc).1
  have h2 := instrAt_of_mem (atPos_head L envV M₀ W_all (hG.pos j) hc').1
  rw [hs, h2] at h1
  exact (Option.some.inj h1).symm

end Inv

section Epi

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat}

/-! ## The epilogue's phase -/

/-- Phase 11 or later is from place 5325 on. -/
def ph7OK : Bool := (List.range 5589).all fun k => decide (11 ≤ ph k) == decide (5325 ≤ k)

theorem ph7OK_ok : ph7OK = true := by decide +kernel

theorem ph7 {k : Nat} (hk : k ≤ 5588) : 11 ≤ ph k ↔ 5325 ≤ k := by
  have := List.all_eq_true.mp ph7OK_ok k (List.mem_range.mpr (by omega))
  simpa using this

/-- From place 5325 on, all 10 commits are made and waited for; every copy comes before. -/
def lateOK : Bool := ((List.range 264).all fun j => cm (5325 + j) == 10 && lw (5325 + j) == 10) &&
  cpaPos.all fun q => decide (cm q < 10)

theorem lateOK_ok : lateOK = true := by decide +kernel

theorem stsh_ge {q : Nat} (hq : q < 5588) (h : kdAt q = .stsh) : epiStart ≤ q := by
  have := List.all_eq_true.mp placesOK_ok q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have h5 := this.1.2
  simp only [h, decide_true] at h5
  exact (of_decide_eq_true h5.symm).1

/-- Once a thread has made an epilogue store, every thread is in phase 11 or later. -/
theorem epi_late {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all src dst ths loc ks δ p) {o : Fin 128} {q : Nat} (hq : kdAt q = .stsh)
    (hqk : q < ks o) : ∀ j, 5325 ≤ ks j := by
  have hko := hG.le o
  have hq3 : epiStart ≤ q := stsh_ge (by simp only [endPos] at hko; omega) hq
  simp only [epiStart] at hq3
  have hp7 : 11 ≤ p := by
    rcases hG.stand o with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
    · rw [← hph]; exact (ph7 (by simp only [endPos] at hko; omega)).mpr (by omega)
    · interval_cases p <;> simp [barsL] at hk <;> omega
  intro j
  have hkj := hG.le j
  rcases hG.stand j with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
  · exact (ph7 (by simp only [endPos] at hkj; omega)).mp (by omega)
  · interval_cases p <;> simp [barsL] at hk <;> omega

/-- In phase 11 or later no copy is in flight. -/
theorem infl_nil {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all src dst ths loc ks δ p) (hl : ∀ j, 5325 ≤ ks j) : loc.inflight = [] := by
  rcases hinf : loc.inflight with _ | ⟨op, rest⟩
  · rfl
  · exfalso
    obtain ⟨o, q, hq, -, -, -, hlw⟩ := hG.infl op (by rw [hinf]; exact List.mem_cons_self ..)
    have hok := lateOK_ok
    simp only [lateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      decide_eq_true_eq] at hok
    have hko := hG.le o
    simp only [endPos] at hko
    obtain ⟨hc, hw⟩ := hok.1 (ks o - 5325) (by have := hl o; omega)
    rw [show 5325 + (ks o - 5325) = ks o by have := hl o; omega] at hc hw
    have hq6 := hok.2 q hq
    have := hlw (by omega)
    omega

/-- The epilogue stores stay when shared memory does and the places only move past other kinds. -/
theorem epi_frame {sh : Mem 𝕜} {ks ks' : Fin 128 → Nat} (h : EpiOK envV sh ks)
    (hks : ∀ o q, kdAt q = .stsh → q < ks' o → q < ks o) : EpiOK envV sh ks' :=
  fun o q hq hqk => h o q hq (hks o q hq hqk)

end Epi

end Sol.TcK512.GemmInvG
