import Sol.TcAnyM.InvT
import Sol.Tc.CtaTr

/-! # The GEMM's CTA invariant for T tiles

The K = 512 invariant `GInv` with its places given by the formulas in T: each thread at its place in
the T-tile trace (or the start), its copy-group count the commits before its place plus an offset;
the threads in one barrier phase; every copy in flight one a thread issued before its place, the
latest to its chunk, in a group not yet waited for; before the epilogue, a chunk whose latest copy
is done holds the global data it read; and each epilogue store left its cell. -/

set_option linter.unusedSectionVars false

namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open Sol.Tc.Gemm (body flat)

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


/-- `body` is a sequence. -/
def stmtTagIsSeqT : Stmt → Bool
  | .seq _ _ => true
  | _ => false

theorem body_tagT : stmtTagIsSeqT body = true := by decide +kernel

/-- The body's instruction at a site. -/
def instrAt (s : Nat) : Option GInstr := (flat body).find? (·.site = s)

/-- Sites are unique in the body, so a site names its instruction. -/
def sitesUnique : Bool := decide ((flat body).map (·.site)).Nodup

theorem sitesUnique_ok : sitesUnique = true := by decide +kernel

theorem find_site_of_mem {l : List GInstr} (hu : (l.map (·.site)).Nodup) {gi : GInstr} (hm : gi ∈ l) :
    l.find? (·.site = gi.site) = some gi := by
  induction l with
  | nil => simp at hm
  | cons g l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : g.site ≠ gi.site := fun he => hu.1 ⟨gi, hm', he.symm⟩
      simp [List.find?_cons, hne, ih hu.2 hm']

theorem instrAt_of_mem {gi : GInstr} (hm : gi ∈ flat body) : instrAt gi.site = some gi :=
  find_site_of_mem (by simpa [sitesUnique] using sitesUnique_ok) hm


/-! ## Copies by place -/

/-- Place `q` issues a copy. -/
def IsCp (T q : Nat) : Prop := ∃ c, c < n_cp T ∧ pos_cp c = q

/-- The chunk key of the copy at place `q`: by the copies before it. -/
def keyOfT (T q : Nat) : Nat × Nat := keyCp (cntT (· == .cpa) T q)

theorem keyOfT_cp {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : keyOfT T (pos_cp c) = keyCp c := by
  unfold keyOfT; rw [cnt_cp h9 hc]

/-- The copy at `q` is the latest to its chunk before place `k`. -/
def LatestT (T q k : Nat) : Prop := ∀ q', IsCp T q' → q < q' → q' < k → keyOfT T q' ≠ keyOfT T q

/-- The first epilogue store. -/
def epiT (T : Nat) : Nat := barLast T + 1241

/-! ## The invariant -/

section Inv

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The GEMM's barrier: `bar.sync 0`. -/
def bid0 : BarId := ⟨0, by decide⟩

variable (L : Launch 𝕜) (envV : Fin 128 → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
  (W_all : Fin 128 → List SymGlobalWrite) (src dst : Fin 128 → Nat → Nat) (M T T0 m : Nat)

/-- Thread `i` is at place `k` of the trace: its start, or as `TInv` says. -/
def AtPosT (i : Fin 128) (k : Nat) (st : SThread 𝕜) : Prop :=
  (k = 0 ∧ st.cont = [body]) ∨
    TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k (fun _ => True) st

/-- Where a thread stands in phase `p`. -/
def StandT (p k : Nat) (st : Status) : Prop :=
  (phT T k = p ∧ (p < n_bar T → k ≤ pos_bar T p) ∧ (st = .running ∨ (k = endT T ∧ st = .exited))) ∨
  (p < n_bar T ∧ k = pos_bar T p + 1 ∧ st = .atBar bid0)

/-- The copy that thread `o` issued at place `q`, as it stands when the thread is at place `k`. -/
def opOfT (δ : Fin 128 → Nat) (o : Fin 128) (q k : Nat) : AsyncOp :=
  .asyncCopy (src o q) (dst o q) 16 16 o.val (if cmT T q < cmT T k then some (cmT T q + δ o) else none)

/-- The 16-byte chunk at `d` of shared memory holds the eight 16-bit values at `s`. -/
def ChunkHoldsT (sh : Mem 𝕜) (d s : Nat) : Prop :=
  ∀ c : Nat, c < 8 → sh.load (d + 2 * c) .w16 = M₀.load (s + 2 * c) .w16

/-- The site of the instruction at place `q` of the T-tile trace. -/
def stSiteT (q : Nat) : Nat :=
  match gemmST M T T0 m q with
  | some s => match s.cont with
    | .instr gi :: _ => gi.site
    | _ => 0
  | none => 0

/-- The epilogue store at site `s` of a thread valued by `E` left its cell in `sh`. -/
def StCellT (E : Var → Option (Val 𝕜)) (sh : Mem 𝕜) (s : Nat) : Prop :=
  ∃ (a : Nat) (v : Val 𝕜), E (.warpValue s 3 1) = some (.int a) ∧ sh.rd a = some ⟨.w64, v⟩ ∧
    (∀ k : Nat, 0 < k → k < 8 → sh.rd (a + k) = none) ∧
    (a % 16 = 8 → ∀ lo hi, sh.rd (a - 8) ≠ some ⟨.w128, .pair lo hi⟩) ∧
    ∀ u, E (.warpValue s 3 0) = some u → Val.Agree .w64 u v ∧ u.IntFits .w64

/-- Every epilogue store each thread has made left its cell. -/
def EpiOKT (sh : Mem 𝕜) (ks : Fin 128 → Nat) : Prop :=
  ∀ (o : Fin 128) (q : Nat), kdT T q = .stsh → q < ks o → StCellT (envV o) sh (stSiteT M T T0 m q)

/-- The CTA invariant at places `ks`, copy-group offsets `δ` and phase `p`. -/
structure GInvT (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) (ks : Fin 128 → Nat) (δ : Fin 128 → Nat)
    (p : Nat) : Prop where
  pos : ∀ i, AtPosT L envV M₀ W_all M T T0 m i (ks i) (ths i)
  le : ∀ i, ks i ≤ endT T
  grp : ∀ i, (ths i).th.cpGroups = cmT T (ks i) + δ i
  ple : p ≤ n_bar T
  stand : ∀ i, StandT T p (ks i) (ths i).th.status
  bars0 : (loc.bars (0, bid0)).count = none ∧ ∀ w, w ∈ (loc.bars (0, bid0)).warps ↔
    (w < 4 ∧ ∀ i : Fin 128, i.val / 32 = w → (ths i).th.status = .atBar bid0)
  barsO : ∀ key, key ≠ (0, bid0) → loc.bars key = {}
  infl : ∀ op ∈ loc.inflight, ∃ (o : Fin 128) (q : Nat), IsCp T q ∧ q < ks o ∧
    op = opOfT src dst T δ o q (ks o) ∧ LatestT T q (ks o) ∧ (cmT T q < cmT T (ks o) → lwT T (ks o) ≤ cmT T q)
  cells : (∀ i, ks i < epiT T) → ∀ (o : Fin 128) (q : Nat), IsCp T q → q < ks o → LatestT T q (ks o) →
    opOfT src dst T δ o q (ks o) ∉ loc.inflight → ChunkHoldsT M₀ loc.shared (dst o q) (src o q)
  epi : EpiOKT envV M T T0 m loc.shared ks

/-- The CTA invariant. -/
def PInvT (ths : Fin 128 → SThread 𝕜) (loc : CTALocal 𝕜) : Prop :=
  ∃ ks δ p, GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p

/-- At launch: every thread at the start, nothing in flight, no barrier round. -/
theorem init_ctaT (h9 : 9 ≤ T) (ths : Fin 128 → SThread 𝕜)
    (h : ∀ i, (ths i).cont = [body] ∧ (ths i).th.status = .running) :
    PInvT L envV M₀ W_all src dst M T T0 m ths { shared := Mem.empty, mbar := fun _ => none } := by
  refine ⟨fun _ => 0, fun i => (ths i).th.cpGroups, 0, ⟨fun i => .inl ⟨rfl, (h i).1⟩, fun _ => Nat.zero_le _,
    fun i => by simp [cmT, cntT, cntF], Nat.zero_le _, fun i => .inl ⟨by simp [phT, cntT, cntF], fun _ => Nat.zero_le _,
    .inl (h i).2⟩, ⟨rfl, fun w => ?_⟩, fun _ _ => rfl, fun op hop => by simp at hop,
    fun _ o q _ hq => absurd hq (by omega), fun o q _ hq => absurd hq (by omega)⟩⟩
  simp only [List.not_mem_nil, false_iff, not_and]
  intro hw hall
  have h0 := hall ⟨w * 32, by omega⟩ (by simp)
  rw [(h _).2] at h0
  cases h0

variable {L envV M₀ W_all src dst M T T0 m}
variable (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

include hM hT0 hm hT h4 in
/-- A thread at a place whose head is an instruction: the instruction is the body's. -/
theorem atPos_headT {i : Fin 128} {k : Nat} {st : SThread 𝕜} {gi : GInstr} {rest : List Stmt}
    (h : AtPosT L envV M₀ W_all M T T0 m i k st) (hc : st.cont = .instr gi :: rest) :
    gi ∈ flat body ∧ ∃ s, gemmST M T T0 m k = some s ∧ s.cont = st.cont := by
  rcases h with ⟨_, h0⟩ | ⟨s, hs, hcont, _⟩
  · rw [hc] at h0
    have hb : body = .instr gi := (List.cons.inj h0).1.symm
    have := body_tagT
    rw [hb] at this
    cases this
  · rw [hcont] at hc
    exact ⟨(head_info_T hM hT0 hm hT h4 hs hc).2.1, s, hs, hcont.symm⟩

include hM hT0 hm hT h4 in
theorem cta_collT {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInvT L envV M₀ W_all src dst M T T0 m ths loc)
    (i : Fin 128) (g : GInstr) (k : List Stmt) (hc : (ths i).cont = .instr g :: k)
    (hcol : g.instr.collective?.isSome = true) : TrCollOK g.instr := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have hmem := (atPos_headT hM hT0 hm hT h4 (hG.pos i) hc).1
  have := List.all_eq_true.mp collsOK_ok g hmem
  simp only [hcol, Bool.not_true, Bool.false_or] at this
  exact trCollOK_of this

include hM hT0 hm hT h4 in
theorem cta_uniqT {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} (hP : PInvT L envV M₀ W_all src dst M T T0 m ths loc)
    (i j : Fin 128) (g : GInstr) (k : List Stmt) (g' : GInstr) (k' : List Stmt)
    (hc : (ths i).cont = .instr g :: k) (hc' : (ths j).cont = .instr g' :: k') (hs : g.site = g'.site) :
    g = g' := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  have h1 := instrAt_of_mem (atPos_headT hM hT0 hm hT h4 (hG.pos i) hc).1
  have h2 := instrAt_of_mem (atPos_headT hM hT0 hm hT h4 (hG.pos j) hc').1
  rw [hs, h2] at h1
  exact (Option.some.inj h1).symm

end Inv

/-! ## The epilogue -/

theorem pos_bar_tail {T j : Nat} (h9 : 9 ≤ T) (hj : j < 4) : pos_bar T (T + j) = barLast T + tail_bar.getD j 0 := by
  unfold pos_bar; rw [if_neg (by omega), if_neg (by omega), show T + j - (2 + (T - 2)) = j by omega]

theorem pos_bar_T {T : Nat} (h9 : 9 ≤ T) : pos_bar T T = barLast T + 520 := by
  have := pos_bar_tail h9 (j := 0) (by omega); simpa [tail_bar] using this

theorem pos_bar_le {T p : Nat} (h9 : 9 ≤ T) (hp : p ≤ T + 1) : pos_bar T p ≤ barLast T + 1040 := by
  rcases Nat.lt_or_ge p T with h | h
  · have := pos_bar_lt h9 (show p < T from h) (by unfold n_bar; omega)
    rw [pos_bar_T h9] at this; omega
  · rcases (show p = T ∨ p = T + 1 by omega) with rfl | rfl
    · rw [pos_bar_T h9]; omega
    · rw [pos_bar_tail h9 (j := 1) (by omega)]; simp [tail_bar]

/-- The start of the late phase: just past the last barrier but one. -/
def lateT (T : Nat) : Nat := barLast T + 1214

/-- A kind's count past its last place is the number of places. -/
theorem cntT_after {pk : Kd → Bool} {T n E : Nat} {pos : Nat → Nat}
    (hlt : ∀ p q, p < q → q < n → pos p < pos q) (hE : ∀ p, p < n → pos p < E)
    (hiff : ∀ k, k < E → ((kdF T k).any pk = true ↔ ∃ p, p < n ∧ pos p = k))
    (hn : 0 < n) {k : Nat} (h1 : pos (n - 1) < k) (h2 : k ≤ E) : cntT pk T k = n := by
  rw [cntT_gap (a := pos (n - 1) + 1) (by omega), cntT_pos_succ hlt hE hiff (n - 1) (by omega)]
  · omega
  · intro x hx1 hx2
    cases h : (kdF T x).any pk
    · rfl
    · obtain ⟨q, hq, rfl⟩ := (hiff x (by omega)).mp h
      rcases Nat.lt_or_ge q (n - 1) with h' | h'
      · have := hlt q (n - 1) h' (by omega); omega
      · obtain rfl : q = n - 1 := by omega
        omega

/-- The phase is `T + 3` or more exactly from the late start on. -/
theorem ph_late {T k : Nat} (h9 : 9 ≤ T) (hk : k ≤ endT T) : T + 3 ≤ phT T k ↔ lateT T ≤ k := by
  have e2 : pos_bar T (T + 2) = barLast T + 1213 := by rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
  constructor
  · intro h
    by_contra hlt
    have := cntT_mono (· == .bar) T (show k ≤ pos_bar T (T + 2) by unfold lateT at hlt; omega)
    rw [cnt_bar h9 (by unfold n_bar; omega)] at this
    unfold phT at h; omega
  · intro h
    have := cntT_mono (· == .bar) T (show pos_bar T (T + 2) + 1 ≤ k by unfold lateT at h; omega)
    rw [cnt_bar_succ h9 (by unfold n_bar; omega)] at this
    unfold phT; omega

def stshOK_pre : Bool := (List.range 846).all fun k => preTab.lookup k != some .stsh
theorem stshOK_pre_ok : stshOK_pre = true := by decide +kernel
def stshOK_trip : Bool := (List.range 578).all fun k => tripTab.lookup k != some .stsh
theorem stshOK_trip_ok : stshOK_trip = true := by decide +kernel
def stshOK_tail : Bool := (List.range 1241).all fun k => tailTab.lookup k != some .stsh
theorem stshOK_tail_ok : stshOK_tail = true := by decide +kernel

/-- The epilogue stores come from the first epilogue store's place on. -/
theorem stsh_geT {T q : Nat} (h9 : 9 ≤ T) (h : kdT T q = .stsh) : epiT T ≤ q := by
  have hb : 1221 ≤ barLast T := by unfold barLast; omega
  have hq : kdF T q = some .stsh := by
    unfold kdT at h; cases hf : kdF T q with
    | none => rw [hf] at h; cases h
    | some kd => rw [hf] at h; simp only [Option.getD_some] at h; rw [h]
  by_contra hlt
  unfold epiT at hlt
  rcases Nat.lt_or_ge q 846 with h1 | h1
  · rw [kdF_at_pre h1] at hq
    have := all_at stshOK_pre_ok h1; simp [hq] at this
  · rcases Nat.lt_or_ge (barLast T) q with h2 | h2
    · rw [kdF_at_tail h2] at hq
      have := all_at stshOK_tail_ok (x := q - barLast T) (by omega); simp [hq] at this
    · rw [kdF_at_trip h1 h2] at hq
      have := all_at stshOK_trip_ok (x := (q - 846) % 578) (Nat.mod_lt _ (by omega)); simp [hq] at this

/-- From the late start to the end, all `T + 2` commits are made and waited for. -/
theorem late_cm_lw {T k : Nat} (h9 : 9 ≤ T) (h1 : lateT T ≤ k) (h2 : k ≤ endT T) :
    cmT T k = T + 2 ∧ lwT T k = T + 2 := by
  have ecm : pos_cm T (n_cm T - 1) = barLast T + 696 := by
    unfold pos_cm n_cm; rw [if_neg (by omega), if_neg (by omega), show 2 + (T - 2) + 2 - 1 - (2 + (T - 2)) = 1 by omega]
    simp [tail_cm]
  have ewt : pos_wt T (n_wt T - 1) = barLast T + 1211 := by
    rw [pos_wt_tail (by unfold n_wt; omega)]; unfold n_wt
    rw [show 1 + (T - 2) + 3 - 1 - (1 + (T - 2)) = 2 by omega]; simp [tail_wt]
  have hcm : ∀ j, barLast T + 696 < j → j ≤ endT T → cmT T j = T + 2 := by
    intro j hj1 hj2
    have := cntT_after (pk := (· == .commit)) (n := n_cm T) (pos := pos_cm T) (E := endT T) (fun _ _ a b => pos_cm_lt h9 a b)
      (fun _ h => pos_cm_end h9 h) (fun _ hk => kdF_cm h9 hk) (by unfold n_cm; omega) (k := j)
      (by rw [ecm]; omega) hj2
    unfold cmT; rw [this]; unfold n_cm; omega
  have hnw : nwT T k = n_wt T := cntT_after (n := n_wt T) (pos := pos_wt T) (E := endT T) (fun _ _ a b => pos_wt_lt h9 a b)
      (fun _ h => pos_wt_end h9 h) (fun _ hk => kdF_wt h9 hk) (by unfold n_wt; omega)
      (by rw [ewt]; unfold lateT at h1; omega) h2
  refine ⟨hcm k (by unfold lateT at h1; omega) h2, ?_⟩
  unfold lwT
  rw [hnw, if_neg (show ¬ (n_wt T = 0) by unfold n_wt; omega), ewt, hcm (barLast T + 1211) (by omega) (by unfold endT; omega)]
  unfold depWt; rw [if_pos (show n_wt T - 1 + 1 = n_wt T by unfold n_wt; omega)]; rfl

/-- Every copy comes before the last commits. -/
theorem cm_cp_lt {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : cmT T (pos_cp c) < T + 2 := by
  rw [cm_cp h9 hc]; unfold n_cp at hc; omega

section Epi

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List SymGlobalWrite} {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat}

/-- Once a thread has made an epilogue store, every thread is in the late phase. -/
theorem epi_lateT (h9 : 9 ≤ T) {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) {o : Fin 128} {q : Nat} (hq : kdT T q = .stsh)
    (hqk : q < ks o) : ∀ j, lateT T ≤ ks j := by
  have hko := hG.le o
  have hq3 := stsh_geT h9 hq
  unfold epiT at hq3
  have e3 : pos_bar T (T + 3) = barLast T + 1273 := by rw [pos_bar_tail h9 (j := 3) (by omega)]; simp [tail_bar]
  have hp7 : T + 3 ≤ p := by
    rcases hG.stand o with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
    · rw [← hph]; exact (ph_late h9 hko).mpr (by unfold lateT; omega)
    · by_contra hlt
      have e2 : pos_bar T (T + 2) = barLast T + 1213 := by rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
      rcases (show p ≤ T + 1 ∨ p = T + 2 by omega) with h' | rfl
      · have := pos_bar_le h9 h'; omega
      · omega
  intro j
  have hkj := hG.le j
  rcases hG.stand j with ⟨hph, -, -⟩ | ⟨hp8, hk, -⟩
  · exact (ph_late h9 hkj).mp (by omega)
  · have hp' : p = T + 3 := by unfold n_bar at hp8; omega
    subst hp'
    rw [hk, e3]; unfold lateT; omega

/-- In the late phase no copy is in flight. -/
theorem infl_nilT (h9 : 9 ≤ T) {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p) (hl : ∀ j, lateT T ≤ ks j) : loc.inflight = [] := by
  rcases hinf : loc.inflight with _ | ⟨op, rest⟩
  · rfl
  · exfalso
    obtain ⟨o, q, ⟨c, hc, rfl⟩, -, -, -, hlw⟩ := hG.infl op (by rw [hinf]; exact List.mem_cons_self ..)
    obtain ⟨hcm, hlwT⟩ := late_cm_lw h9 (hl o) (hG.le o)
    have := cm_cp_lt h9 hc
    have := hlw (by omega)
    omega

/-- The epilogue stores stay when shared memory does and the places only move past other kinds. -/
theorem epi_frameT {sh : Mem 𝕜} {ks ks' : Fin 128 → Nat} (h : EpiOKT envV M T T0 m sh ks)
    (hks : ∀ o q, kdT T q = .stsh → q < ks' o → q < ks o) : EpiOKT envV M T T0 m sh ks' :=
  fun o q hq hqk => h o q hq (hks o q hq hqk)

end Epi

end Sol.TcAnyM.ThreadM
