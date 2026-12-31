import Sol.Tc.GemmInstr

/-! # The GEMM launch's grid theorem

Global writes happen only at the four output stores; each is 32-bit, unguarded and in the C tile,
and every read is below it. With the CTA obligation `gemmCtaFull` this gives
`sgrid_finished_finalMem_sound_of_noClc` for the launch (`gemm_grid`). -/

namespace Sol.Tc.GemmGrid
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRun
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
  have hie' : pathExecT 0 DL TL block ps rmR decAll pr (.instr gi) = some r := hie
  simp only [pathExecT] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; exact .inl rfl
  · exact .inl (shvCase_w hie')
  · exact .inl (tcCase_w hie')
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie'
    have := pure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

open Sol.Tc.GemmPos Sol.Tc.GemmFoot Sol.Tc.GemmAddr Sol.Tc.GemmInv
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert

/-- The writes the step at `3200 + m` records. -/
def wrList (m : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN body iex decAll m (ck 16) with
  | some c => match cdecode body c with
    | some s => match s.cont with
      | .instr gi :: _ => (iex s.regs gi).map (·.writes)
      | _ => none
    | none => none
  | none => none

/-- The output writes: 16 per thread, 32-bit, unguarded, tid-only addresses, each 4-aligned in the C
tile `[cB, cB + 8192)`, all 2048 distinct. -/
def wrCheck (ws : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  ws.length == 16 && ws.all (fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
      isTidOnlyIntTerm w.addr) &&
    let xs := (List.range 128).flatMap fun t => ws.map fun w => (evalTidOnly t w.addr).getD (-1)
    xs.all (fun x => decide (cB ≤ x) && decide (x + 4 ≤ cB + 8192) && x % 4 == 0) &&
      chainLt (msort 12 (xs.map Int.toNat))

def wrOK : Bool :=
  match wrList 8, wrList 31, wrList 54, wrList 74 with
  | some l1, some l2, some l3, some l4 => wrCheck (l1 ++ l2 ++ l3 ++ l4)
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrOK_ok : wrOK = true := by decide +kernel

/-- The copies read the A and B tiles, below the C tile: `[aB, cB)`. -/
def srcRangeOK : Bool := (List.range 128).all fun t => cpaPos.all fun q =>
  decide (aB ≤ (srcN t q : ℤ)) && decide ((srcN t q : ℤ) + 16 ≤ cB)

theorem srcRangeOK_ok : srcRangeOK = true := by decide +kernel

theorem src_range {t q : Nat} (ht : t < 128) (hq : q ∈ cpaPos) : aB ≤ (srcN t q : ℤ) ∧ (srcN t q : ℤ) + 16 ≤ cB := by
  have := List.all_eq_true.mp (List.all_eq_true.mp srcRangeOK_ok t (List.mem_range.mpr ht)) q hq
  simpa using this

/-- A step's writes come from a place with an instruction at its head. -/
theorem writes_mem {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    (h : sw ∈ writesAt iex decAll gemmS k) :
    ∃ s gi rest r, gemmS k = some s ∧ s.cont = .instr gi :: rest ∧ iex s.regs gi = some r ∧ sw ∈ r.writes := by
  unfold writesAt at h
  rcases hs : gemmS k with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases ht : tstep iex decAll s with _ | ⟨s', r⟩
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
    (h : sw ∈ writesAt iex decAll gemmS k) :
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
    rcases hcs : cstepN body iex decAll m (ck 16) with _ | c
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
    (h : sw ∈ writesAt iex decAll gemmS k) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ isTidOnlyIntTerm sw.addr = true ∧
      ∀ t < 128, ∃ x, evalTidOnly t sw.addr = some x ∧ cB ≤ x ∧ x + 4 ≤ cB + 8192 ∧ x % 4 = 0 := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : wrCheck (l1 ++ l2 ++ l3 ++ l4) = true := by
    have h0 := wrOK_ok
    unfold wrOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  unfold wrCheck at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨_hlen, hall⟩, hxs, _hch⟩ := hok
  have hsw := hall sw hm
  obtain ⟨⟨hw, hg⟩, hT⟩ := hsw
  refine ⟨hw, ?_, hT, fun t ht => ?_⟩
  · split at hg
    · assumption
    · cases hg
  · have := hxs ((evalTidOnly t sw.addr).getD (-1))
      (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_map.mpr ⟨sw, hm, rfl⟩⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases hx : evalTidOnly t sw.addr with _ | x
    · rw [hx] at this; simp [cB, bB, aB, KK] at this
    · rw [hx] at this; exact ⟨x, rfl, this.1.1, this.1.2, this.2⟩

/-! ## The grid -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜}

open Sol.Tc.GemmEnv Sol.Tc.GemmInstr PtxSem.Symbolic.GridSoundVal

theorem w_all_facts {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all i) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ isTidOnlyIntTerm sw.addr = true ∧
      ∀ t < 128, ∃ x, evalTidOnly t sw.addr = some x ∧ cB ≤ x ∧ x + 4 ≤ cB + 8192 ∧ x % 4 = 0 := by
  obtain ⟨k, hk⟩ := hWc_ok i sw h
  exact out_facts hk

/-- Where an output write runs: in the C tile, 4-aligned, 32 bits. -/
theorem runs_at {c : Fin Lg.nctaid.size} {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all i) {a : Nat}
    (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    sw.width = .w32 ∧ cB ≤ (a : ℤ) ∧ (a : ℤ) + 4 ≤ cB + 8192 ∧ a % 4 = 0 := by
  obtain ⟨hw, -, hT, hall⟩ := w_all_facts h
  obtain ⟨x, hx, h1, h2, h3⟩ := hall i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  rw [evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hT, hx] at ha
  simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at ha
  subst ha
  exact ⟨hw, h1, h2, by omega⟩

theorem reads_below {i : Fin 128} {a : Nat} {w : Width} (h : R_env i a w) :
    w = .w16 ∧ aB ≤ (a : ℤ) ∧ (a : ℤ) + 2 ≤ cB := by
  obtain ⟨rfl, q, hq, c, hc, rfl⟩ := h
  obtain ⟨h1, h2⟩ := src_range i.isLt hq
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> omega

theorem grid_rsi (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) < cB → (y : ℤ) + cl.w.bytes ≤ cB) :
    GridReadsSeeInitial (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i)
      (fun _ i => R_env i) := by
  intro c₁ i₁ sw a_w hsw hr c₂ i₂ a_r w_r hR
  obtain ⟨hw, h1, -, -⟩ := runs_at hsw hr
  obtain ⟨rfl, h3, h4⟩ := reads_below hR
  have e4 : sw.width.bytes = 4 := by rw [hw]; rfl
  have e2 : Width.w16.bytes = 2 := rfl
  rw [e4, e2]
  refine ⟨.inr (by omega), fun y cl hy ho => ?_⟩
  simp only [Mem.overlaps, decide_eq_true_eq] at ho
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := ho
  have h7' : ((y : Nat) : ℤ) < (a_r : ℤ) + 2 := by exact_mod_cast h7
  have h6' : (a_w : ℤ) < ((y : Nat) : ℤ) + (cl.w.bytes : ℤ) := by exact_mod_cast h6
  have := hcut y cl hy (by omega)
  omega

theorem grid_one :
    GridOneWriter (m := Lg.nctaid.size) M₀ (fun c i => envV Lg M₀ c i) (fun _ i => W_all i) := by
  intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ ⟨ho1, ho2⟩
  obtain ⟨hw₁, -, -, ha₁⟩ := runs_at h₁ hr₁
  obtain ⟨hw₂, -, -, ha₂⟩ := runs_at h₂ hr₂
  have e1 : sw₁.width.bytes = 4 := by rw [hw₁]; rfl
  have e2 : sw₂.width.bytes = 4 := by rw [hw₂]; rfl
  exact ⟨by omega, by rw [hw₁, hw₂]⟩

theorem grid_w8 : ∀ (_ : Fin Lg.nctaid.size) (i : Fin 128), ∀ sw ∈ W_all i, sw.width.bytes ≤ 8 := by
  intro _ i sw h
  rw [(w_all_facts h).1]; decide

/-- The GEMM launch's grid theorem: once every thread has finished, global memory's cells are
disjoint, every output write's cell holds a value agreeing with its symbolic value, and every other
cell outside the writes holds what it held at launch. -/
theorem gemm_grid (hF : Sol.Tc.GemmLaunch.FixedLaunch Lg)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q c, o < 128 → q ∈ cpaPos → c < 8 →
      ∃ r : 𝕜, M₀.load (srcN o q + 2 * c) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) < cB → (y : ℤ) + cl.w.bytes ≤ cB)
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
    (allR := fun _ i => R_env i) _ (fun c => gemmCtaFull (c := c) hF hM16 hMb)
    (fun c loc hl op hop => by
      obtain ⟨src, dst, size, m, t, g, rfl⟩ := hl op hop
      rfl)
    regs hdisj hle8 (grid_rsi hcut) grid_one grid_w8 hrun hfin

end Sol.Tc.GemmGrid
