import Sol.Tc.SymTc

/-! # Lanes at a tensor-core collective, from their derivations

What a thread's `SymStmtT` derivation says at an `ldmatrix` or `mma.sync` it waits at, and how
its invariant comes back after the warp step: the facts the CTA proof needs from each lane, in the
same way as the fork's `lane_src` and `lane_after_shfl` for shuffles.

* `symStmtT_ldm_inv`, `symStmtT_mma_inv`, `symStmtT_cpa_inv`: inversion of a derivation at one
  such instruction (through any `weaken` steps).
* `lane_ldm_addr`, `lane_mma_opnd`: a lane's row address, and its A, B and C registers, are the
  valuation's items at its occurrence.
* `lane_after_tc`: once the lane's result registers hold values that the valuation's result items
  read as, the lane's invariant holds one statement further on. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Setting result registers -/

theorem setTc_base_gen (site role n : Nat) :
    ∀ (ds : List (Reg B32)) (k : Nat) (r : SymRegs),
      ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (tcVar site role j n))) r).base = r.base
  | [], _, _ => rfl
  | d :: ds, k, r => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [setTc_base_gen site role n ds (k + 1)]; rfl

theorem setTc_base (r : SymRegs) (site role n : Nat) (ds : List (Reg B32)) :
    (setTc r site role n ds).base = r.base := setTc_base_gen site role n ds 0 r

/-- Registers set one by one, in order. -/
def setRegs (rf : RegFile 𝕜) (ds : List (Reg B32)) (vs : List (Val 𝕜)) : RegFile 𝕜 :=
  (ds.zip vs).foldl (fun rf (d, v) => rf.set d v) rf

theorem thread_fold_set (ds : List (Reg B32)) (vs : List (Val 𝕜)) :
    ∀ th : Thread 𝕜, ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th) =
      { th with regs := setRegs th.regs ds vs } := by
  induction ds generalizing vs with
  | nil => intro th; rfl
  | cons d ds ih =>
    intro th
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.foldl_cons, setRegs]
      rw [ih vs]; rfl

theorem describes_setTc_gen {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (site role n : Nat) :
    ∀ (ds : List (Reg B32)) (vs : List (Val 𝕜)) (k : Nat) (r : SymRegs) (rf : RegFile 𝕜),
      vs.length = ds.length → r.DescribesVal envV M₀ rf →
      (∀ j v, vs[j]? = some v → ∀ u, envV (tcVar site role (j + k) n) = some u →
        Val.Agree .w32 u v ∧ u.IntFits .w32) →
      ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (tcVar site role j n))) r).DescribesVal
        envV M₀ (setRegs rf ds vs)
  | [], _, _, _, _, _, hr, _ => by simpa [setRegs] using hr
  | d :: ds, [], _, _, _, hlen, _, _ => by simp at hlen
  | d :: ds, v :: vs, k, r, rf, hlen, hr, hv => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    have h1 : (r.set B32 d.idx (.var (tcVar site role k n))).DescribesVal envV M₀ (rf.set d v) :=
      hr.set d (readsValBits_of_app1_eq (w := .w32) (x := .var (tcVar site role k n)) (v := v)
        (fun u hu => hv 0 v rfl u (by simpa [SymTerm.evalVal] using hu)) (fun _ => ⟨rfl, rfl, rfl⟩)
        (fun h => by cases h) (fun h => by cases h))
    have := describes_setTc_gen site role n ds vs (k + 1) _ _ (by simpa using hlen) h1
      (fun j v' hj u hu => by
        have := hv (j + 1) v' (by simpa using hj) u (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hu)
        exact this)
    simpa [setRegs, List.zip_cons_cons, List.foldl_cons] using this

theorem describes_setTc {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {site role n : Nat}
    {ds : List (Reg B32)} {vs : List (Val 𝕜)} {r : SymRegs} {rf : RegFile 𝕜}
    (hlen : vs.length = ds.length) (hr : r.DescribesVal envV M₀ rf)
    (hv : ∀ j v, vs[j]? = some v → ∀ u, envV (tcVar site role j n) = some u →
      Val.Agree .w32 u v ∧ u.IntFits .w32) :
    (setTc r site role n ds).DescribesVal envV M₀ (setRegs rf ds vs) :=
  describes_setTc_gen site role n ds vs 0 r rf hlen hr (fun j v hj u hu => hv j v hj u (by simpa using hu))

/-! ## Inversion at a tensor-core instruction -/

section Inv

variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}

theorem symStmtT_ldm_inv {r r₁ : SymRegs} {g : GInstr} {ws : List SymGlobalWrite} {e : Bool}
    {tr : Bool} {ds : List (Reg B32)} {a : Address B32}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e)
    (hg : g.instr = .ldmatrix tr ds a) :
    ws = [] ∧ e = false ∧ r₁.base = r.base ∧ ∃ n, OccIs envV M₀ K g.site r n ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? a = some p → envV (tcVar g.site 5 0 n) = some (.int p)) ∧
      ∀ rf, (setTc r g.site 4 n ds).DescribesVal envV M₀ rf → r₁.DescribesVal envV M₀ rf := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ _ _ hntc => cases hS; rw [hg] at hntc; cases hntc
  | instr_ldm hgi hguard hocc haddr =>
    cases hS; rw [hg] at hgi; cases hgi
    exact ⟨rfl, rfl, setTc_base _ _ _ _ _, _, hocc, haddr, fun _ h => h⟩
  | weaken hbase hpost _ ih =>
    obtain ⟨h1, h2, h3, n, h4, h5, h6⟩ := ih hS
    exact ⟨h1, h2, hbase.trans h3, n, h4, h5, fun rf hrf => hpost rf (h6 rf hrf)⟩
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_cpa hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_st8 hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

theorem symStmtT_mma_inv {r r₁ : SymRegs} {g : GInstr} {ws : List SymGlobalWrite} {e : Bool}
    {sp : MmaShape} {ty : WgElem} {d a b c : List (Reg B32)} {f : Bool}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e)
    (hg : g.instr = .mmaSync sp ty d a b c f) :
    ws = [] ∧ e = false ∧ r₁.base = r.base ∧ ∃ n, OccIs envV M₀ K g.site r n ∧
      (∀ j (x : Reg B32), a[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar g.site 7 j n)) ∧
      (∀ j (x : Reg B32), b[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar g.site 8 j n)) ∧
      (∀ j (x : Reg B32), c[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar g.site 9 j n)) ∧
      ∀ rf, (setTc r g.site 6 n d).DescribesVal envV M₀ rf → r₁.DescribesVal envV M₀ rf := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ _ _ hntc => cases hS; rw [hg] at hntc; cases hntc
  | instr_mma hgi hguard hocc ha hb hc =>
    cases hS; rw [hg] at hgi; cases hgi
    exact ⟨rfl, rfl, setTc_base _ _ _ _ _, _, hocc, ha, hb, hc, fun _ h => h⟩
  | weaken hbase hpost _ ih =>
    obtain ⟨h1, h2, h3, n, h4, h5, h6, h7, h8⟩ := ih hS
    exact ⟨h1, h2, hbase.trans h3, n, h4, h5, h6, h7, fun rf hrf => hpost rf (h8 rf hrf)⟩
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_cpa hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_st8 hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

theorem symStmtT_cpa_inv {r r₁ : SymRegs} {g : GInstr} {ws : List SymGlobalWrite} {e : Bool}
    {dA : Address B32} {sA : Address B64} {size : Nat} {o : Operand B32}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e)
    (hg : g.instr = .cpAsync dA sA size (some o)) :
    ws = [] ∧ e = false ∧ r₁.base = r.base ∧ ∃ n, OccIs envV M₀ K g.site r n ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? dA = some p → envV (tcVar g.site 10 0 n) = some (.int p)) ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? sA = some p → envV (tcVar g.site 11 0 n) = some (.int p)) ∧
      (r.opnd o).evalVal envV M₀ = envV (tcVar g.site 12 0 n) ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? sA = some p → p % 16 = 0 → ∀ z : ℤ, (r.opnd o).evalVal envV M₀ = some (.int z) →
        ∀ j, 2 * j + 2 ≤ z.toNat → R_env (p + 2 * j) .w16) ∧
      ∀ rf, r.DescribesVal envV M₀ rf → r₁.DescribesVal envV M₀ rf := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ _ _ hntc => cases hS; rw [hg] at hntc; cases hntc
  | instr_cpa hgi hguard hocc hdst hsrc hsz hfoot =>
    cases hS; rw [hg] at hgi; cases hgi
    exact ⟨rfl, rfl, rfl, _, hocc, hdst, hsrc, hsz, hfoot, fun _ h => h⟩
  | weaken hbase hpost _ ih =>
    obtain ⟨h1, h2, h3, n, h4, h5, h6, h7, h7', h8⟩ := ih hS
    exact ⟨h1, h2, hbase.trans h3, n, h4, h5, h6, h7, h7', fun rf hrf => hpost rf (h8 rf hrf)⟩
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_st8 hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

end Inv

/-! ## A lane's facts, from its thread invariant -/

section Lane

variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r_init r_final : SymRegs} {body : Stmt}
  {W_all : List SymGlobalWrite} {e : Bool}
  (hinit : ∀ rf : RegFile 𝕜,
      r_init.DescribesVal envV M₀ rf ∧
      r_init.BaseReadsVal envV M₀ { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid })
  (hbody : SymStmtT L tid envV M₀ R_env K r_init body r_final W_all e)

include hinit hbody in
/-- A lane at an `ldmatrix`: its occurrence, and its row address is the valuation's item 5 there. -/
theorem lane_ldm_addr {σ : SymRegs × (SymGlobalWrite → Prop)} {st : SThread 𝕜}
    (hinv : (hbody.toThreadSim hinit).inv σ st)
    {g : GInstr} {kᵢ : List Stmt} {tr : Bool} {ds : List (Reg B32)} {a : Address B32}
    (hc : st.cont = .instr g :: kᵢ) (hgi : g.instr = .ldmatrix tr ds a) :
    ∃ n, OccIs envV M₀ K g.site σ.1 n ∧
      ∀ p, st.th.addr? a = some p → envV (tcVar g.site 5 0 n) = some (.int p) := by
  obtain ⟨ws_rem, hr, hbase, _, hcont, _, _⟩ := hinv
  rw [hc] at hcont
  cases hcont with
  | cons _ hs _ =>
    obtain ⟨_, _, _, n, hocc, haddr, _⟩ := symStmtT_ldm_inv hs hgi
    exact ⟨n, hocc, fun p hp => haddr st.th p hr hbase hp⟩

include hinit hbody in
/-- A lane at an `mma.sync`: its occurrence, and its A, B and C registers read as the valuation's
items 7, 8 and 9 there. -/
theorem lane_mma_opnd {σ : SymRegs × (SymGlobalWrite → Prop)} {st : SThread 𝕜}
    (hinv : (hbody.toThreadSim hinit).inv σ st)
    {g : GInstr} {kᵢ : List Stmt} {sp : MmaShape} {ty : WgElem} {d a b c : List (Reg B32)} {f : Bool}
    (hc : st.cont = .instr g :: kᵢ) (hgi : g.instr = .mmaSync sp ty d a b c f) :
    ∃ n, OccIs envV M₀ K g.site σ.1 n ∧
      (∀ j (x : Reg B32), a[j]? = some x → ∀ u, envV (tcVar g.site 7 j n) = some u →
        Val.Agree .w32 u (st.th.regs.get x) ∧ u.IntFits .w32) ∧
      (∀ j (x : Reg B32), b[j]? = some x → ∀ u, envV (tcVar g.site 8 j n) = some u →
        Val.Agree .w32 u (st.th.regs.get x) ∧ u.IntFits .w32) ∧
      (∀ j (x : Reg B32), c[j]? = some x → ∀ u, envV (tcVar g.site 9 j n) = some u →
        Val.Agree .w32 u (st.th.regs.get x) ∧ u.IntFits .w32) := by
  obtain ⟨ws_rem, hr, hbase, _, hcont, _, _⟩ := hinv
  rw [hc] at hcont
  cases hcont with
  | cons _ hs _ =>
    obtain ⟨_, _, _, n, hocc, ha, hb, hcc, _⟩ := symStmtT_mma_inv hs hgi
    have hrd : ∀ (x : Reg B32), ReadsValDirect envV M₀ (.bits .w32) (σ.1.get B32 x.idx) (st.th.regs.get x) :=
      fun x => (hr B32 x.idx).direct
    refine ⟨n, hocc, ?_, ?_, ?_⟩
    · intro j x hj u hu; rw [← ha j x hj] at hu; exact hrd x u hu
    · intro j x hj u hu; rw [← hb j x hj] at hu; exact hrd x u hu
    · intro j x hj u hu; rw [← hcc j x hj] at hu; exact hrd x u hu

include hinit hbody in
/-- After the warp step, a lane at an `ldmatrix` (kind 4) or `mma.sync` (kind 6) whose result
registers `ds` got values `vs` that the valuation's result items read as satisfies its thread
invariant again, one statement further on. -/
theorem lane_after_tc {σ : SymRegs × (SymGlobalWrite → Prop)} {st : SThread 𝕜}
    (hinv : (hbody.toThreadSim hinit).inv σ st)
    {g : GInstr} {kᵢ : List Stmt} (hc : st.cont = .instr g :: kᵢ)
    {role n : Nat} {ds : List (Reg B32)}
    (hpost : ∀ r₁ ws e, SymStmtT L tid envV M₀ R_env K σ.1 (.instr g) r₁ ws e →
      ws = [] ∧ e = false ∧ r₁.base = σ.1.base ∧
        ∀ rf, (setTc σ.1 g.site role n ds).DescribesVal envV M₀ rf → r₁.DescribesVal envV M₀ rf)
    {th' : Thread 𝕜} {vs : List (Val 𝕜)} (hlen : vs.length = ds.length)
    (hregs : th'.regs = setRegs st.th.regs ds vs) (hstat : th'.status = .running)
    (hsb : th'.sharedBase = st.th.sharedBase)
    (hv : ∀ j v, vs[j]? = some v → ∀ u, envV (tcVar g.site role j n) = some u →
      Val.Agree .w32 u v ∧ u.IntFits .w32) :
    ∃ σ', (hbody.toThreadSim hinit).inv σ' { th := th', cont := kᵢ } ∧ ∀ sw, σ'.2 sw ↔ σ.2 sw := by
  obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
  rw [hc] at hcont
  cases hcont with
  | @cons _ r₁ _ _ _ ws₁ ws₂ _ _ hs hk =>
    obtain ⟨hws1, _, hb1, hpost'⟩ := hpost _ _ _ hs
    subst hws1
    refine ⟨(r₁, σ.2), ⟨ws₂, ?_, ?_, ?_, hk, ?_, ?_⟩, fun _ => Iff.rfl⟩
    · apply hpost'
      rw [hregs]
      exact describes_setTc hlen hr hv
    · exact baseReadsVal_congr hbase hb1 hsb
    · intro hex; simp only at hex; rw [hstat] at hex; cases hex
    · intro sw hsw; exact hsub sw (by simpa using hsw)
    · intro sw hsw a' hrun
      rcases hcov sw hsw a' hrun with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)

end Lane

end Sol.Tc.SymTc
