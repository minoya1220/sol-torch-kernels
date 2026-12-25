import Sol.Tc.GemmInstrG

/-! # The GEMM launch's grid theorem

Global writes happen only at the four output stores; each is 32-bit, unguarded and in the C tile,
and every read is below it. With the CTA obligation `gemmCtaFull` this gives
`sgrid_finished_finalMem_sound_of_noClc` for the launch (`gemm_grid`). -/

namespace Sol.Tc.GemmGridG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Sol.Tc.Gemm (body flat)

theorem tcCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCase T defV pr gi = some r) : r.writes = [] := by
  unfold tcCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldmatrix tr ds a =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.ldm.lookup (gi.site, n) with _ | A <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; rfl
  case cpAsync dA sA size o =>
    rcases o with _ | o
    · simp at h
    simp only at h
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.cpa.lookup (gi.site, n) with _ | ⟨Dt, St, z⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h
    rfl

theorem shvCase_w {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shvCase T defV pr gi = some r) : r.writes = [] := by
  unfold shvCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldv sp t w ds a =>
    cases sp <;> cases w <;> simp only at h <;> try (cases h; done)
    rcases hA : T.ldv.lookup gi.site with _ | A <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; rfl
  case st sp t w a v =>
    cases sp <;> simp only at h <;> try (cases h; done)
    rcases hA : T.stw.lookup gi.site with _ | ⟨A, V⟩ <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; rfl

theorem shCase_w {D : ExecCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shCase D defV pr gi = some r) : r.writes = [] := by
  unfold shCase at h
  split at h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · split at h
    · split_ifs at h; cases h; rfl
    · cases h
  · cases h; rfl
  · cases h


theorem pure_w {D : ExecCfg} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : pureExecStmtD D block ps pr (.instr gi) = some r)
    (h1 : ∀ t w a v, gi.instr ≠ .st .global t w a v) :
    r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  simp only [pureExecStmtD] at h
  split at h
  · cases h; rename_i hs; exact .inl (shCase_w hs)
  split at h
  all_goals (repeat' (first | split at h | split_ifs at h))
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact absurd ‹_› (h1 _ _ _ _))
    | (exact .inr ⟨_, _, _, _, by assumption⟩)

/-- The body stores nothing to global memory but by `st.global.v`. -/
def noGStOK : Bool := (flat body).all fun g => match g.instr with
  | .st .global .. => false | _ => true

theorem noGStOK_ok : noGStOK = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Global writes only at a global vector store. -/
theorem iex_w {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) : r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  have hng := List.all_eq_true.mp noGStOK_ok gi hm
  have hie' : pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi) = some r := hie
  simp only [pathExecT] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; exact .inl rfl
  · exact .inl (shvCase_w hie')
  · exact .inl (tcCase_w hie')
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie'
    have := pure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

open Sol.Tc.GemmPosG Sol.Tc.GemmFootG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert

/-- The writes the step at `3200 + m` records. -/
def wrList (m : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN body iex decAllG m (ck 16) with
  | some c => match cdecode body c with
    | some s => match s.cont with
      | .instr gi :: _ => (iex s.regs gi).map (·.writes)
      | _ => none
    | none => none
  | none => none

/-- Thread `t`'s write address polynomial: 4-aligned, in the C tensor `[pC, pC + 2 M N)`. -/
def inC (p : Sol.Tc.Poly.Poly) : Bool :=
  allDvd 4 p && decide (0 ≤ (ival Bd (sub p (scale 16 (atom 6)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 6)) (scale 8192 (mul mP nP))) (add p (const 4)))).1)

/-- The output writes: 16 per thread, 32-bit, unguarded, each thread's address a polynomial in C. -/
def wrCheck (ws : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  ws.length == 16 && ws.all (fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
      (List.range 128).all fun t => match pev (CT t) w.addr with
        | some p => inC p
        | none => false)

def wrOK : Bool :=
  match wrList 8, wrList 31, wrList 54, wrList 74 with
  | some l1, some l2, some l3, some l4 => wrCheck (l1 ++ l2 ++ l3 ++ l4)
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrOK_ok : wrOK = true := by decide +kernel

/-- A copy source polynomial in the A tensor `[pA, pA + 2 M K)` or the B tensor `[pB, pB + 2 N K)`. -/
def inAB (p : Sol.Tc.Poly.Poly) : Bool :=
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 4)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 4)) (scale 32768 mP)) (add p (const 16)))).1)) ||
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 5)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 5)) (scale 32768 nP)) (add p (const 16)))).1))

def srcRangeOK : Bool := (List.range 128).all fun t => cpaPos.all fun q => inAB (srcP t q)

theorem srcRangeOK_ok : srcRangeOK = true := by decide +kernel

/-- A step's writes come from a place with an instruction at its head. -/
theorem writes_mem {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    ∃ s gi rest r, gemmS k = some s ∧ s.cont = .instr gi :: rest ∧ iex s.regs gi = some r ∧ sw ∈ r.writes := by
  unfold writesAt at h
  rcases hs : gemmS k with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases ht : tstep iex decAllG s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only at h
  unfold tstep at ht
  split_ifs at ht
  split at ht
  case h_6 gi rest hc =>
    split at ht
    · cases ht
    unfold tinstr at ht
    rcases hie : iex s.regs gi with _ | r'
    · rw [hie] at ht; cases ht
    rw [hie] at ht
    simp only at ht
    split_ifs at ht <;>
      (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht
       exact ⟨s, gi, rest, r', rfl, hc, hie, h⟩)
  all_goals (repeat' split at ht)
  all_goals first
    | (cases ht; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht; simp [SymTc.nilRes] at h)

/-- Every write of the trace is one of the 16 output writes the check covered. -/
theorem write_out {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    ∃ l1 l2 l3 l4, wrList 8 = some l1 ∧ wrList 31 = some l2 ∧ wrList 54 = some l3 ∧ wrList 74 = some l4 ∧
      sw ∈ l1 ++ l2 ++ l3 ++ l4 := by
  obtain ⟨s, gi, rest, r, hs, hc, hie, hsw⟩ := writes_mem h
  obtain ⟨hk, htab, hmem, -⟩ := head_info hs hc
  have hw := iex_w hie hmem
  rcases hw with hw | ⟨t, w, a, vs, hgi⟩
  · rw [hw] at hsw; cases hsw
  have hok := wrOK_ok
  unfold wrOK at hok
  rcases h1 : wrList 8 with _ | l1 <;> rcases h2 : wrList 31 with _ | l2 <;>
    rcases h3 : wrList 54 with _ | l3 <;> rcases h4 : wrList 74 with _ | l4 <;>
    simp only [h1, h2, h3, h4, Bool.false_eq_true] at hok
  refine ⟨l1, l2, l3, l4, rfl, rfl, rfl, rfl, ?_⟩
  have hok2 := stvPlOK_ok
  simp only [stvPlOK, Bool.and_eq_true, List.all_eq_true] at hok2
  have hsite := hok2.1 gi hmem
  rw [hgi] at hsite
  have hpl := hok2.2 k (List.mem_range.mpr hk)
  rw [htab] at hpl
  have hk4 : k = 3200 + 8 ∨ k = 3200 + 31 ∨ k = 3200 + 54 ∨ k = 3200 + 74 := by
    simp at hsite hpl; omega
  have key : ∀ m l, wrList m = some l → k = 3200 + m → sw ∈ l := by
    intro m l hl hkm
    subst hkm
    rw [gemmS_late] at hs
    unfold wrList at hl
    rcases hcs : cstepN body iex decAllG m (ck 16) with _ | c
    · rw [hcs] at hs; cases hs
    rw [hcs, Option.bind_some] at hs
    simp only [hcs, hs, hc, hie, Option.map_some, Option.some.injEq] at hl
    rw [← hl]; exact hsw
  simp only [List.mem_append]
  rcases hk4 with h | h | h | h
  · exact .inl (.inl (.inl (key 8 l1 h1 h)))
  · exact .inl (.inl (.inr (key 31 l2 h2 h)))
  · exact .inl (.inr (key 54 l3 h3 h))
  · exact .inr (key 74 l4 h4 h)

set_option maxRecDepth 100000 in
/-- What the check says of one output write. -/
theorem out_facts {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} {k : Nat}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ ∀ t < 128, ∃ p, pev (CT t) sw.addr = some p ∧ inC p = true := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : wrCheck (l1 ++ l2 ++ l3 ++ l4) = true := by
    have h0 := wrOK_ok
    unfold wrOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  unfold wrCheck at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨_hlen, hall⟩ := hok
  obtain ⟨⟨hw, hg⟩, hT⟩ := hall sw hm
  refine ⟨hw, ?_, fun t ht => ?_⟩
  · split at hg
    · assumption
    · cases hg
  · have := hT t (List.mem_range.mpr ht)
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this

/-! ## The grid -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

open Sol.Tc.GemmEnvG Sol.Tc.GemmInstrG Sol.Tc.GemmLaunchG PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

theorem w_all_facts {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all i) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ ∀ t < 128, ∃ p, pev (CT t) sw.addr = some p ∧ inC p = true := by
  obtain ⟨k, hk⟩ := hWc_ok i sw h
  exact out_facts hk

section
variable (hF : LaunchG Lg pA pB pC)
include hF

theorem eval_mP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) mP = Lg.nctaid.x := by
  have := (dim3_pos_lt c.isLt).1
  simp only [mP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOf]; omega

theorem eval_nP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) nP = Lg.nctaid.y := by
  have := (dim3_pos_lt c.isLt).2.1
  simp only [nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOf]; omega

theorem eval_a4 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 4) = pA := by
  have h := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have := hF.pA16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a5 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 5) = pB := by
  have h := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have := hF.pB16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a6 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 6) = pC := by
  have h := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have := hF.pC16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

/-- A polynomial in C, at the CTA's symbol values. -/
theorem inC_eval (c : Fin Lg.nctaid.size) {p : Sol.Tc.Poly.Poly} (hc : inC p = true) :
    (pC : ℤ) ≤ eval (aOf Lg c) p ∧ eval (aOf Lg c) p + 4 ≤ pC + 8192 * Lg.nctaid.x * Lg.nctaid.y ∧
      4 ∣ eval (aOf Lg c) p := by
  have hA := inB_ok hF c
  unfold inC at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hd, h1⟩, h2⟩ := hc
  have b1 := (Sol.Tc.Poly.ival_sound hA (sub p (scale 16 (atom 6)))).1
  have b2 := (Sol.Tc.Poly.ival_sound hA (sub (add (scale 16 (atom 6)) (scale 8192 (mul mP nP))) (add p (const 4)))).1
  simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_const, eval_mP hF c, eval_nP hF c, eval_a6 hF c] at b1 b2
  refine ⟨by omega, by nlinarith, ⟨_, Sol.Tc.Poly.eval_divBy _ hd⟩⟩

/-- Where an output write runs: in the C tensor, 4-aligned, 32 bits. -/
theorem runs_at {c : Fin Lg.nctaid.size} {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all i) {a : Nat}
    (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    sw.width = .w32 ∧ (pC : ℤ) ≤ (a : ℤ) ∧ (a : ℤ) + 4 ≤ pC + 8192 * Lg.nctaid.x * Lg.nctaid.y ∧ a % 4 = 0 := by
  obtain ⟨hw, -, hall⟩ := w_all_facts h
  obtain ⟨p, hp, hc⟩ := hall i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  have hA := inB_ok hF c
  rw [evalV_of (conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hp)] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  obtain ⟨h1, h2, h3⟩ := inC_eval hF c hc
  rw [ha] at h1 h2 h3
  exact ⟨hw, h1, h2, by omega⟩

/-- The copies read the A or the B tensor. -/
theorem reads_in {c : Fin Lg.nctaid.size} {i : Fin 128} {a : Nat} {w : Width} (h : R_env (aOf Lg c) i a w) :
    w = .w16 ∧ (((pA : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pA + 32768 * Lg.nctaid.x) ∨
      ((pB : ℤ) ≤ a ∧ (a : ℤ) + 2 ≤ pB + 32768 * Lg.nctaid.y)) := by
  obtain ⟨rfl, q, hq, cc, hcc, rfl⟩ := h
  have hA := inB_ok hF c
  have hok := List.all_eq_true.mp (List.all_eq_true.mp srcRangeOK_ok i.val (List.mem_range.mpr i.isLt)) q hq
  unfold inAB at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨rfl, ?_⟩
  have hs : (srcN (aOf Lg c) i.val q : ℤ) = max (eval (aOf Lg c) (srcP i.val q)) 0 := by
    simp only [srcN]; omega
  push_cast
  rcases hok with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have b1 := (Sol.Tc.Poly.ival_sound hA (sub (srcP i.val q) (scale 16 (atom 4)))).1
    have b2 := (Sol.Tc.Poly.ival_sound hA (sub (add (scale 16 (atom 4)) (scale 32768 mP)) (add (srcP i.val q) (const 16)))).1
    simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale,
      Sol.Tc.Poly.eval_const, eval_mP hF c, eval_a4 hF c] at b1 b2
    left; constructor <;> omega
  · have b1 := (Sol.Tc.Poly.ival_sound hA (sub (srcP i.val q) (scale 16 (atom 5)))).1
    have b2 := (Sol.Tc.Poly.ival_sound hA (sub (add (scale 16 (atom 5)) (scale 32768 nP)) (add (srcP i.val q) (const 16)))).1
    simp only [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale,
      Sol.Tc.Poly.eval_const, eval_nP hF c, eval_a5 hF c] at b1 b2
    right; constructor <;> omega

/-- The C tensor's bytes. -/
abbrev Cend : ℤ := pC + 8192 * Lg.nctaid.x * Lg.nctaid.y

theorem grid_rsi
    (hregA : (pA : ℤ) + 32768 * Lg.nctaid.x ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 32768 * Lg.nctaid.y ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC))) :
    GridReadsSeeInitial (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i)
      (fun c i => R_env (aOf Lg c) i) := by
  intro c₁ i₁ sw a_w hsw hr c₂ i₂ a_r w_r hR
  obtain ⟨hw, h1, h2, -⟩ := runs_at hF hsw hr
  obtain ⟨rfl, hin⟩ := reads_in hF hR
  have e4 : sw.width.bytes = 4 := by rw [hw]; rfl
  have e2 : Width.w16.bytes = 2 := rfl
  rw [e4, e2]
  have hout : (a_r : ℤ) + 2 ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ a_r := by
    simp only [Cend] at hregA hregB ⊢; omega
  simp only [Cend] at hout hcut
  refine ⟨by omega, fun y cl hy ho => ?_⟩
  simp only [Mem.overlaps, decide_eq_true_eq] at ho
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := ho
  have h5' : ((y : Nat) : ℤ) < (a_w : ℤ) + 4 := by exact_mod_cast h5
  have h6' : (a_w : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h6
  have h7' : ((y : Nat) : ℤ) < (a_r : ℤ) + 2 := by exact_mod_cast h7
  have h8' : (a_r : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h8
  have := hcut y cl hy
  omega

theorem grid_one :
    GridOneWriter (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ ⟨ho1, ho2⟩
  obtain ⟨hw₁, -, -, ha₁⟩ := runs_at hF h₁ hr₁
  obtain ⟨hw₂, -, -, ha₂⟩ := runs_at hF h₂ hr₂
  have e1 : sw₁.width.bytes = 4 := by rw [hw₁]; rfl
  have e2 : sw₂.width.bytes = 4 := by rw [hw₂]; rfl
  exact ⟨by omega, by rw [hw₁, hw₂]⟩

end

theorem grid_w8 : ∀ (_ : Fin Lg.nctaid.size) (i : Fin 128), ∀ sw ∈ W_all i, sw.width.bytes ≤ 8 := by
  intro _ i sw h
  rw [(w_all_facts h).1]; decide

/-- The GEMM's grid theorem for a general launch: once every thread of every CTA has finished,
global memory's cells are disjoint, every output write's cell holds a value agreeing with its
symbolic value, and every other cell outside the writes holds what it held at launch. -/
theorem gemm_grid (hF : LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (c : Fin Lg.nctaid.size) o q cc, o < 128 → q ∈ cpaPos → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + 32768 * Lg.nctaid.x ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + 32768 * Lg.nctaid.y ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin Lg.nctaid.size) (i : Fin 128) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ W_all i → sw.RunsAt (envV Lg M₀ c i) M₀ a →
      ∃ (c' : Fin Lg.nctaid.size) (i' : Fin 128) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ W_all i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV Lg M₀ c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV Lg M₀ c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i) a →
      g_f.global.rd a = M₀.rd a) :=
  sgrid_finished_finalMem_sound_of_noClc (envV := fun c i => envV Lg M₀ c i) (allW := fun _ i => W_all i)
    (allR := fun c i => R_env (aOf Lg c) i) _ (fun c => gemmCtaFull (c := c) hF hM16 (hMb c))
    (fun c loc hl op hop => by
      obtain ⟨src, dst, size, m, t, g, rfl⟩ := hl op hop
      rfl)
    regs hdisj hle8 (grid_rsi hF hregA hregB hcut) (grid_one hF) grid_w8 hrun hfin

end Sol.Tc.GemmGridG
