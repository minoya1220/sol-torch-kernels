import Sol.TcK512.GemmPosE
import Sol.TcK512.GemmInvG
import Sol.Tc.CtaTrI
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

namespace Sol.TcK512.GemmInvE
open Sol.Tc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmPosE
open Sol.TcK512.GemmPosG (Kd kdOf instrAt instrAt_of_mem stmtTagIsSeq)
open Sol.TcK512.GemmInvG (barsL cmsL waitsL cpaPos epiStart trCollB trCollOK_of collsOK collsOK_ok body_tag ph cm lw keyOf Latest
  bid0 ph7OK ph7OK_ok ph7 lateOK lateOK_ok)
open Sol.Tc.Gemm (body flat)

/-! ## The places of each kind -/

/-- The places check against the kernel-checked table. -/
def placesOK : Bool :=
  (List.range kE).all fun k =>
    let kd := kdAt 0 k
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
    let kd := kdAt 0 k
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
    let kd := kdAt 0 k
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
    let kd := kdAt 0 k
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
    let kd := kdAt 0 k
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
    let kd := kdAt 0 k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem placesOK_c5 : (List.range' 5000 511).all (fun k =>
    let kd := kdAt 0 k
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
  have hN : kE = 5511 := rfl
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

/-- The tails' places: no barrier, commit, copy, wait or shared store; each choice's tail
starts at the shared trace's end. -/
def tailsOK : Bool :=
  (List.range 16).all fun m => (List.range (lenV m)).all fun j =>
    let kd := kdAt m (kE + j)
    !(decide (kd = .bar) || decide (kd = .commit) || decide (kd = .cpa) || decide (kd = .stsh) ||
      decide (kd = .stvsh) || (match kd with | .wait _ => true | _ => false))

set_option maxRecDepth 100000 in
theorem tailsOK_ok : tailsOK = true := by decide +kernel

/-- Place `k` of choice `m`'s trace, before the tail: the shared table's. -/
theorem tabAt_pre (m : Nat) {k : Nat} (hk : k < kE) : tabAt m k = tabAt 0 k := by
  simp [tabAt, tabAtV, hk]

theorem kdAt_pre (m : Nat) {k : Nat} (hk : k < kE) : kdAt m k = kdAt 0 k := by
  simp [kdAt, tabAt_pre m hk]

/-- A shared store of choice 0's table is before the tail. -/
theorem kdAt0_stsh_lt {q : Nat} (hq : kdAt 0 q = .stsh) : q < kE := by
  by_contra hge
  by_cases hl : q < endV 0
  · have := List.all_eq_true.mp (List.all_eq_true.mp tailsOK_ok 0 (List.mem_range.mpr (by decide))) (q - kE)
      (List.mem_range.mpr (by simp only [endV] at hl; omega))
    rw [show kE + (q - kE) = q by omega, hq] at this
    simp at this
  · have hn : tabAtV 0 q = none := by
      simp only [tabAtV, show ¬ q < kE from hge, if_false]
      exact List.getElem?_eq_none (by
        have := (stretchTabOK_eq (tailV (m := 0) (by decide)).1).2.1
        simp only [endV] at hl; omega)
    simp [kdAt, tabAt, hn] at hq

/-- Every choice's trace ends by place 3,276 (the full-tile trace's end). -/
theorem endV_le {m : Nat} (hm : m < 16) : endV m ≤ 5588 := by
  have : ∀ m, m < 16 → lenV m ≤ 77 := by decide
  have := this m hm; simp only [endV, kE]; omega

/-- The places of each kind, at every place of every choice's trace. -/
theorem places_at {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) :
    let kd := kdAt m k
    (decide (kd = .bar) == barsL.contains k) = true ∧
    (decide (kd = .commit) == cmsL.contains k) = true ∧
    (decide (kd = .cpa) == cpaPos.contains k) = true ∧
    (match kd with
      | .wait n => waitsL.contains (k, n)
      | _ => !(waitsL.map (·.1)).contains k) = true ∧
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0)) = true ∧
    (k < epiStart || !(decide (kd = .stvsh))) = true := by
  intro kd
  by_cases hkE : k < kE
  · have := List.all_eq_true.mp placesOK_ok k (List.mem_range.mpr hkE)
    simp only [Bool.and_eq_true] at this
    simp only [kd, kdAt_pre m hkE]
    exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · have ht := List.all_eq_true.mp (List.all_eq_true.mp tailsOK_ok m (List.mem_range.mpr hm)) (k - kE)
      (List.mem_range.mpr (by simp only [endV] at hk; omega))
    rw [show kE + (k - kE) = k by omega] at ht
    have hkd : kd = kdAt m k := rfl
    rw [← hkd] at ht
    replace hkE : 5511 ≤ k := by simp only [kE] at hkE; omega
    have hnb : ¬ k ∈ barsL := by intro h; simp [barsL] at h; omega
    have hnc : ¬ k ∈ cmsL := by intro h; simp [cmsL] at h; omega
    have hnp : ¬ k ∈ cpaPos := by intro h; simp [cpaPos] at h; omega
    have hnw : ¬ k ∈ waitsL.map (·.1) := by intro h; simp [waitsL] at h; omega
    have hnw' : ∀ n, ¬ (k, n) ∈ waitsL := by intro n h; simp [waitsL] at h; omega
    have hep : ¬ (epiStart ≤ k ∧ k ≤ 5382 ∧ k % 2 = 0) := by simp only [epiStart]; omega
    have hep' : ¬ k < epiStart := by simp only [epiStart]; omega
    rcases kd with _ | _ | _ | n | _ | _ | _ | _ | _ | _ <;> simp_all <;> omega

/-! ## The invariant -/

section Inv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable (L : Launch 𝕜) (envV : Fin 128 → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
  (W_all : Fin 128 → List SymGlobalWrite) (src dst szs : Fin 128 → Nat → Nat) (mv : Fin 128 → Nat)

/-- Thread `i` is at place `k` of the trace: its start, or as `TInv` says. -/
def AtPos (i : Fin 128) (k : Nat) (st : SThread 𝕜) : Prop :=
  (k = 0 ∧ st.cont = [body]) ∨ TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k (fun _ => True) st

/-- Where a thread stands in phase `p` (after `p` barriers): between barriers `p - 1` and `p`, or
arrived at barrier `p` and waiting there. -/
def Stand (p k : Nat) (st : Status) : Prop :=
  (ph k = p ∧ (p < 12 → k ≤ barsL.getD p 0) ∧ (st = .running ∨ (kE ≤ k ∧ st = .exited))) ∨
  (p < 12 ∧ k = barsL.getD p 0 + 1 ∧ st = .atBar bid0)

/-- The copy that thread `o` issued at place `q`, as it stands when the thread is at place `k`:
committed once a commit lies between, in group `cm q` plus the thread's offset. -/
def opOf (δ : Fin 128 → Nat) (o : Fin 128) (q k : Nat) : AsyncOp :=
  .asyncCopy (src o q) (dst o q) 16 (szs o q) o.val (if cm q < cm k then some (cm q + δ o) else none)

/-- The 16-byte chunk at `d` of shared memory holds what a copy of source size `z` from `s` leaves:
the eight 16-bit values at `s` in the launch's global memory (`z = 16`), or zeros (`z = 0`, a row
past the matrix). -/
def ChunkHolds (sh : Mem 𝕜) (d s z : Nat) : Prop :=
  ∀ c : Nat, c < 8 → sh.load (d + 2 * c) .w16 = if z = 16 then M₀.load (s + 2 * c) .w16 else some (.int 0)

/-- The site of the instruction at place `q`. -/
def stSite (q : Nat) : Nat := (tabAt 0 q).1.1 - 1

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
  ∀ (o : Fin 128) (q : Nat), kdAt 0 q = .stsh → q < ks o → StCell (envV o) sh (stSite q)

/-- The CTA invariant at places `ks`, copy-group offsets `δ` and phase `p`. -/
structure GInv (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) (ks : Fin 128 → Nat) (δ : Fin 128 → Nat)
    (p : Nat) : Prop where
  var : ∀ i, mv i < 16
  pos : ∀ i, AtPos L envV M₀ W_all mv i (ks i) (ths i)
  le : ∀ i, ks i ≤ endV (mv i)
  grp : ∀ i, (ths i).th.cpGroups = cm (ks i) + δ i
  ple : p ≤ 12
  stand : ∀ i, Stand p (ks i) (ths i).th.status
  bars0 : (loc.bars (0, bid0)).count = none ∧ ∀ w, w ∈ (loc.bars (0, bid0)).warps ↔
    (w < 4 ∧ ∀ i : Fin 128, i.val / 32 = w → (ths i).th.status = .atBar bid0)
  barsO : ∀ key, key ≠ (0, bid0) → loc.bars key = {}
  infl : ∀ op ∈ loc.inflight, ∃ (o : Fin 128) (q : Nat), q ∈ cpaPos ∧ q < ks o ∧
    op = opOf src dst szs δ o q (ks o) ∧ Latest q (ks o) ∧ (cm q < cm (ks o) → lw (ks o) ≤ cm q)
  cells : (∀ i, ks i < epiStart) → ∀ (o : Fin 128) (q : Nat), q ∈ cpaPos → q < ks o → Latest q (ks o) →
    opOf src dst szs δ o q (ks o) ∉ loc.inflight → ChunkHolds M₀ loc.shared (dst o q) (src o q) (szs o q)
  epi : EpiOK envV loc.shared ks

/-- The CTA invariant. -/
def PInv (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) : Prop :=
  ∃ ks δ p, GInv L envV M₀ W_all src dst szs mv ths loc ks δ p

/-- At launch: every thread at the start, nothing in flight, no barrier round. -/
theorem init_cta (hmv : ∀ i, mv i < 16) (ths : Fin 128 → SThread 𝕜) (h : ∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) :
    PInv L envV M₀ W_all src dst szs mv ths { shared := Mem.empty, mbar := fun _ => none } := by
  refine ⟨fun _ => 0, fun i => (ths i).th.cpGroups, 0, ⟨hmv, fun i => .inl ⟨rfl, (h i).1⟩, fun _ => Nat.zero_le _,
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
    (hm : mv i < 16) (h : AtPos L envV M₀ W_all mv i k st) (hc : st.cont = .instr gi :: rest) :
    gi ∈ flat body ∧ ∃ s, gemmSV (mv i) k = some s ∧ s.cont = st.cont := by
  rcases h with ⟨_, h0⟩ | ⟨s, hs, hcont, _⟩
  · rw [hc] at h0
    have hb : body = .instr gi := (List.cons.inj h0).1.symm
    have := body_tag
    rw [hb] at this
    cases this
  · rw [hcont] at hc
    exact ⟨(head_info hm hs hc).2.2.1, s, hs, hcont.symm⟩

theorem cta_coll {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInv L envV M₀ W_all src dst szs mv ths loc)
    (i : Fin 128) (g : GInstr) (k : List Stmt) (hc : (ths i).cont = .instr g :: k)
    (hcol : g.instr.collective?.isSome = true) : TrCollOK g.instr := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hmem := (atPos_head L envV M₀ W_all mv (hG.var i) (hG.pos i) hc).1
  have := List.all_eq_true.mp collsOK_ok g hmem
  simp only [hcol, Bool.not_true, Bool.false_or] at this
  exact trCollOK_of this

theorem cta_uniq {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInv L envV M₀ W_all src dst szs mv ths loc)
    (i j : Fin 128) (g : GInstr) (k : List Stmt) (g' : GInstr) (k' : List Stmt)
    (hc : (ths i).cont = .instr g :: k) (hc' : (ths j).cont = .instr g' :: k') (hs : g.site = g'.site) :
    g = g' := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have h1 := instrAt_of_mem (atPos_head L envV M₀ W_all mv (hG.var i) (hG.pos i) hc).1
  have h2 := instrAt_of_mem (atPos_head L envV M₀ W_all mv (hG.var j) (hG.pos j) hc').1
  rw [hs, h2] at h1
  exact (Option.some.inj h1).symm

end Inv

section Epi

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst szs : Fin 128 → Nat → Nat} {mv : Fin 128 → Nat}

/-! ## The epilogue's phase -/

theorem stsh_ge {q : Nat} (hq : q < kE) (h : kdAt 0 q = .stsh) : epiStart ≤ q := by
  have := List.all_eq_true.mp placesOK_ok q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have h5 := this.1.2
  simp only [h, decide_true] at h5
  exact (of_decide_eq_true h5.symm).1

/-- Once a thread has made an epilogue store, every thread is in phase 7 or later. -/
theorem epi_late {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all src dst szs mv ths loc ks δ p) {o : Fin 128} {q : Nat} (hq : kdAt 0 q = .stsh)
    (hqk : q < ks o) : ∀ j, 5325 ≤ ks j := by
  have hko := le_trans (hG.le o) (endV_le (hG.var o))
  have hq3 : epiStart ≤ q := by
    by_contra hlt
    exact hlt (stsh_ge (by simp only [epiStart] at hlt; simp only [kE]; omega) hq)
  simp only [epiStart] at hq3
  have hp7 : 11 ≤ p := by
    rcases hG.stand o with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
    · rw [← hph]; exact (ph7 (by omega)).mpr (by omega)
    · interval_cases p <;> simp [barsL] at hk <;> omega
  intro j
  have hkj := le_trans (hG.le j) (endV_le (hG.var j))
  rcases hG.stand j with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
  · exact (ph7 (by omega)).mp (by omega)
  · interval_cases p <;> simp [barsL] at hk <;> omega

/-- In phase 7 or later no copy is in flight. -/
theorem infl_nil {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L envV M₀ W_all src dst szs mv ths loc ks δ p) (hl : ∀ j, 5325 ≤ ks j) : loc.inflight = [] := by
  rcases hinf : loc.inflight with _ | ⟨op, rest⟩
  · rfl
  · exfalso
    obtain ⟨o, q, hq, -, -, -, hlw⟩ := hG.infl op (by rw [hinf]; exact List.mem_cons_self ..)
    have hok := lateOK_ok
    simp only [lateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      decide_eq_true_eq] at hok
    have hko := le_trans (hG.le o) (endV_le (hG.var o))
    obtain ⟨hc, hw⟩ := hok.1 (ks o - 5325) (by have := hl o; omega)
    rw [show 5325 + (ks o - 5325) = ks o by have := hl o; omega] at hc hw
    have hq6 := hok.2 q hq
    have := hlw (by omega)
    omega

/-- The epilogue stores stay when shared memory does and the places only move past other kinds. -/
theorem epi_frame {sh : Mem 𝕜} {ks ks' : Fin 128 → Nat} (h : EpiOK envV sh ks)
    (hks : ∀ o q, kdAt 0 q = .stsh → q < ks' o → q < ks o) : EpiOK envV sh ks' :=
  fun o q hq hqk => h o q hq (hks o q hq hqk)

end Epi

end Sol.TcK512.GemmInvE
