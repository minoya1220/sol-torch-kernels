import Sol.MNRun
import Sol.PathGridShL
import Sol.RowSumTheorem

/-!
# The 128-lane row variance and mean for one fixed launch: soundness of the pieces

`Sol.VarTheorem` for `var_mean` (four values per lane, each through its own shared buffer), with two
output writes per team: as `RowSum2Theorem`, with any number of shared stores and loads: every store's cells are distinct across stores and
storing lanes, and each load pulls from one store.

The valuations (`envR2`: the grid's, extended by the recorded exchange steps), the designated shared
values (`Dsh`), and the facts the grid theorem asks for, from the kernel-decided checks in
`Sol.MNCheck*`, which are passed as hypotheses here.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv Sol.WarpEnv2

namespace Sol.MN

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A term that uses every integer parameter as an integer, so that `E` marks them as integer
parameters. -/
def paramSum : SymTerm :=
  let pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
  let addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w64) (addB (pv 24 .w32) (addB (pv 28 .w32)
    (addB (pv 32 .w32) (addB (pv 36 .w32) (addB (pv 40 .w32) (pv 44 .w32))))))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

structure FixedLaunch (L : Launch 𝕜) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨1, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  param : ∀ off w z, pval off w = some z → MemRead.load L.param off w = some (.int z)

theorem paramsOk : (E.params.all fun p => match pval p.1 p.2 with
    | some z => decide (0 ≤ z ∧ z < 2 ^ p.2.bits) | none => false) = true := by decide

theorem launchFits {L : Launch 𝕜} (hF : FixedLaunch L) : E.LaunchFits block L := by
  refine ⟨hF.ntid, rfl, by rw [hF.nctaid]; decide, by rw [hF.nctaid]; decide,
    by rw [hF.nctaid]; decide, fun p hp => Or.inl ?_⟩
  have h := List.all_eq_true.mp paramsOk p hp
  cases hv : pval p.1 p.2 with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv] at h
    have hz := of_decide_eq_true h
    have hload := hF.param p.1 p.2 z hv
    have hint : MemRead.intAt? L.param p.1 p.2 = some z := by
      simp [MemRead.intAt?, hload]
    refine ⟨by simp [ParamFits, hint], ?_, ?_⟩ <;> simp only [paramInt, hint, Option.getD_some]
    · exact hz.1
    · exact hz.2

theorem nctaid_size {L : Launch 𝕜} (hF : FixedLaunch L) : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl

/-! ## Facts about the recorded steps, decided by the kernel -/

theorem findOwn_mem {v : Var} : ∀ {st : List Stg} {act : Nat → Bool} {T : SymTerm},
    findOwn v st = some (act, T) → Stg.own v act T ∈ st
  | [], _, _, h => by simp [findOwn] at h
  | s :: rest, act, T, h => by
    cases s with
    | own v' a' T' =>
      simp only [findOwn] at h
      split_ifs at h with hv
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst hv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findOwn_mem h)
    | pull v' s' T' => simp only [findOwn] at h; exact List.mem_cons_of_mem _ (findOwn_mem h)

theorem findPull_mem {v : Var} : ∀ {st : List Stg} {src : Nat → Nat} {T : SymTerm},
    findPull v st = some (src, T) → Stg.pull v src T ∈ st
  | [], _, _, h => by simp [findPull] at h
  | s :: rest, src, T, h => by
    cases s with
    | pull v' s' T' =>
      simp only [findPull] at h
      split_ifs at h with hv
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst hv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findPull_mem h)
    | own v' a' T' => simp only [findPull] at h; exact List.mem_cons_of_mem _ (findPull_mem h)

/-- The shared stores (site, address, value) and loads (site, address). -/
def stores : List (Nat × SymTerm × SymTerm) := stshOf stgs

def loads : List (Nat × SymTerm) := ldshOf stgs

/-! The kernel-decided facts about the steps, one check each. -/

def okVars : Bool := stgs.all fun s => match s.var with | .warpValue .. => true | _ => false

def okBcast : Bool := match findPull (.warpValue bcastSite 0 0) stgs with
  | some (_, T) => symTermEq T (.const 0)
  | none => false

def okActs : Bool := stgs.all fun s => match s with
  | .own (.warpValue _ 1 0) act _ => (List.range 256).all act
  | .own (.warpValue _ 2 1) act _ => (List.range 256).all act
  | .own (.warpValue _ 3 _) act _ => (List.range 256).all fun t => act t == storer t
  | .own (.warpValue _ 4 _) act _ => (List.range 256).all act
  | _ => true

def okSites : Bool := stgs.all fun s => match s.var with
  | .warpValue x 3 _ => (stores.map (·.1)).contains x
  | .warpValue x 2 _ => (loads.map (·.1)).contains x
  | _ => true

/-- No site has two stores or two loads. -/
def okOne : Bool := decide (stores.map (·.1)).Nodup && decide (loads.map (·.1)).Nodup

/-- Every store's address is known at every storing lane, and no two (store, lane) pairs share a cell. -/
def okStAddr : Bool :=
  stores.all (fun s => storers.all fun w => (s.2.1.eval (ceT w)).isSome) &&
  stores.all (fun s₁ => stores.all fun s₂ => storers.all fun w₁ => storers.all fun w₂ =>
    (s₁.1 == s₂.1 && w₁ == w₂) || s₁.2.1.eval (ceT w₁) != s₂.2.1.eval (ceT w₂))

/-- Each load pulls one store's value from the lane whose cell it reads. -/
def okLd : Bool := loads.all fun l => match findPull (.warpValue l.1 2 0) stgs with
  | some (src, V) => stores.any fun s => symTermEq V s.2.2 && (List.range 256).all fun t =>
      decide (src t < 256) && storer (src t) && (l.2.eval (ceT t)).isSome &&
      s.2.1.eval (ceT (src t)) == l.2.eval (ceT t)
  | none => false

def shflOk (g : GInstr) : Bool := match g.instr with
  | .shfl .bfly _ none _ (.imm k) (.imm 31) _ =>
    match findOwn (.warpValue g.site 1 0) stgs, findPull (.warpValue g.site 0 0) stgs with
    | some (_, T₁), some (src, T₂) => symTermEq T₁ T₂ && (List.range 256).all fun t => src t == bflySrc k.toNat t
    | _, _ => false
  | .shfl .idx _ none _ (.imm 0) (.imm 31) _ =>
    match findOwn (.warpValue g.site 1 0) stgs, findPull (.warpValue g.site 0 0) stgs with
    | some (_, T₁), some (src, T₂) => symTermEq T₁ T₂ && (List.range 256).all fun t => src t == idxSrc t
    | _, _ => false
  | _ => true

def okShfl : Bool := (shfls body).all shflOk

attribute [local irreducible] stgs

/-! ## The valuations -/

/-- Each thread's valuation: the grid's, extended by the recorded exchange steps. -/
noncomputable def envR2 (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    Fin E.ntid → Var → Option (Val 𝕜) :=
  stgEnvs M₀ stgs (gridEnvV L E.ntid c)

theorem envR2_extends (hv : okVars = true) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin E.ntid) : EnvExtends L E.ntid c i (envR2 L M₀ c i) := by
  intro v hnv
  apply stgEnvs_other
  intro hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  have := List.all_eq_true.mp hv s hs
  split at this
  · rename_i a b c' he; exact hnv a b c' he
  · cases this

theorem bcast_val (hwf : stgWF stgs = true) (hb : okBcast = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    envR2 L M₀ c i (.warpValue 8 0 0) = some (.int 0) := by
  unfold okBcast at hb
  split at hb
  · rename_i src T hf
    rw [symTermEq_iff] at hb; subst hb
    have := stgEnvs_pull M₀ hwf (findPull_mem hf) (gridEnvV L E.ntid c) i
    simp only [bcastSite] at this
    rw [envR2, this]; rfl
  · cases hb

set_option maxRecDepth 20000 in
theorem ceT_sound2 (hwf : stgWF stgs = true) (hv : okVars = true) (hb : okBcast = true)
    {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ConcSound (ceT i.val) (envR2 L M₀ c i) M₀ := by
  have hc : c.val = 0 := by have h1 := nctaid_size hF; have := c.isLt; omega
  have hext := envR2_extends hv M₀ c i
  refine ⟨fun x z h => ?_, fun a w z h => by simp [ceT, ceL] at h⟩
  unfold ceT at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    rw [hext _ (by intros; simp)]; simp [gridEnvV, threadEnv]
  · unfold ceL at h
    split at h
    all_goals first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; exact bcast_val hwf hb M₀ c i)
      | (rw [hext _ (by intros; simp)]; simp only [gridEnvV, threadEnv]; exact hF.param _ _ _ h)
      | (simp only [Option.some.injEq] at h; subst h
         rw [hext _ (by intros; simp)]
         simp [gridEnvV, threadEnv, Dim3.pos, hF.nctaid, hc, Launch.sreg])

theorem ceL_sub {t : Nat} {x : Var} {z : ℤ} (h : ceL x = some z) : ceT t x = some z := by
  unfold ceT; split
  · simp [ceL] at h
  · exact h

theorem int_of_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hce : ConcSound (ceT i) envV M₀) {t : SymTerm} {z : ℤ} (h : t.eval (ceT i) = some z) :
    t.evalVal envV M₀ = some (.int z) := SymTerm.evalVal_of_eval M₀ hce.var hce.cell t h

theorem uniConst_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (ceT i) envV M₀) : RegMapSound uniConst envV M₀ := by
  intro τ t v hr
  unfold uniConst
  split
  · exact hr
  · split
    · rename_i z hz
      split
      · rename_i hall
        have hzi : t.eval (ceT i) = some z := by
          have := List.all_eq_true.mp hall i (mem_lanes hi)
          simpa using this
        exact readsVal_const_of_eval hr (SymTerm.evalVal_of_eval M₀ hce.var hce.cell t hzi)
      · exact hr
    · exact hr

theorem rmR_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (ceT i) envV M₀) : RegMapSound rmR envV M₀ := by
  have h1 : ConcSound ceL envV M₀ :=
    ⟨fun x z h => hce.var x z (ceL_sub h), fun a w z h => by simp [ceL] at h⟩
  exact regMapSound_comp (regMapSound_concTerm h1) (uniConst_sound hi hce)

theorem decC_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (ceT i) envV M₀) :
    ∀ g b, decC (cls i) g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decC at h
  cases hb0 : decOf (rep (cls i)) g with
  | none => rw [hb0] at h; cases h
  | some b0 =>
    rw [hb0] at h
    simp only at h
    split_ifs at h with hall
    simp only [Option.some.injEq] at h; subst h
    have hi' := List.all_eq_true.mp hall i (mem_lanes hi)
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hi'
    unfold decOf at hb0
    split at hb0
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · rename_i hv; simp only [Option.some.injEq] at hb0; subst hb0
      exact (int_of_eval hce (by rw [hi', hv])).trans (by simp)
    · cases hb0

/-! ## The exchange hypotheses of the grid theorem -/

theorem lt256 (i : Fin E.ntid) : i.val < 256 := i.isLt

theorem lookup_filterMap {β : Type} {f : Stg → Option (Nat × β)} :
    ∀ {st : List Stg} {k : Nat} {v : β}, (st.filterMap f).lookup k = some v → ∃ s ∈ st, f s = some (k, v)
  | [], _, _, h => by simp at h
  | s :: rest, k, v, h => by
    rw [List.filterMap_cons] at h
    cases hf : f s with
    | none =>
      rw [hf] at h
      obtain ⟨s', hs', hf'⟩ := lookup_filterMap h
      exact ⟨s', List.mem_cons_of_mem _ hs', hf'⟩
    | some b =>
      rw [hf] at h
      simp only [List.lookup] at h
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h; subst h
        have : b.1 = k := by simpa using (beq_iff_eq.mp hb).symm
        exact ⟨s, List.mem_cons_self, by rw [hf]; cases b; simp_all⟩
      · obtain ⟨s', hs', hf'⟩ := lookup_filterMap h
        exact ⟨s', List.mem_cons_of_mem _ hs', hf'⟩

theorem act_all (ha : okActs = true) {s : Stg} (hs : s ∈ stgs) {x p m : Nat} {act : Nat → Bool} {T : SymTerm}
    (he : s = .own (.warpValue x p m) act T) (hpm : (p = 1 ∧ m = 0) ∨ (p = 2 ∧ m = 1) ∨ p = 4) (i : Fin E.ntid) :
    act i.val = true := by
  have := List.all_eq_true.mp ha s hs
  subst he
  rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;>
    simpa using List.all_eq_true.mp this i.val (List.mem_range.mpr (lt256 i))

theorem act_storer (ha : okActs = true) {s : Stg} (hs : s ∈ stgs) {x m : Nat} {act : Nat → Bool} {T : SymTerm}
    (he : s = .own (.warpValue x 3 m) act T) (i : Fin E.ntid) : act i.val = storer i.val := by
  have := List.all_eq_true.mp ha s hs
  subst he
  have h2 := List.all_eq_true.mp this i.val (List.mem_range.mpr (lt256 i))
  simpa using h2

/-- The named values: each pairs a term with the variable an every-lane step gives its value. -/
theorem lets_val (hwf : stgWF stgs = true) (ha : okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ T v, (T, v) ∈ letsOf stgs → envR2 L M₀ c i v = T.evalVal (envR2 L M₀ c i) M₀ := by
  intro T v hm
  obtain ⟨s, hs, hf⟩ := List.mem_filterMap.mp hm
  have : ∃ x m act, s = .own (.warpValue x 4 m) act T ∧ v = .warpValue x 4 m := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, _, _, rfl, rfl⟩
    · intro hf; cases hf
  obtain ⟨x, m, act, rfl, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inr (Or.inr rfl)) i)]

theorem rmL_sound (hwf : stgWF stgs = true) (ha : okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hce : ConcSound (ceT i.val) (envR2 L M₀ c i) M₀) :
    RegMapSound rmL (envR2 L M₀ c i) M₀ :=
  regMapSound_comp (rmR_sound i.isLt hce) (Sol.letRep_sound (lets_val hwf ha M₀ c i))

theorem hshfl_ok (hwf : stgWF stgs = true) (ha : okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (site : Nat) (T : SymTerm)
    (h : (shflsOf stgs).lookup site = some T) :
    T.evalVal (envR2 L M₀ c i) M₀ = envR2 L M₀ c i (.warpValue site 1 0) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act, s = .own (.warpValue site 1 0) act T := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, rfl⟩
    · intro hf; cases hf
  obtain ⟨act, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inl ⟨rfl, rfl⟩) i)]

theorem hldsh_ok (hwf : stgWF stgs = true) (ha : okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (site : Nat) (A : SymTerm)
    (h : (ldshOf stgs).lookup site = some A) :
    A.evalVal (envR2 L M₀ c i) M₀ = envR2 L M₀ c i (.warpValue site 2 1) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act, s = .own (.warpValue site 2 1) act A := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, rfl⟩
    · intro hf; cases hf
  obtain ⟨act, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) i)]

theorem hstsh_ok (hwf : stgWF stgs = true) (ha : okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) (hst : storer i.val = true) (site : Nat) (A V : SymTerm)
    (h : (stshOf stgs).lookup site = some (A, V)) :
    A.evalVal (envR2 L M₀ c i) M₀ = envR2 L M₀ c i (.warpValue site 3 1) ∧
      V.evalVal (envR2 L M₀ c i) M₀ = envR2 L M₀ c i (.warpValue site 3 0) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act act', s = .own (.warpValue site 3 1) act A ∧
      Stg.own (.warpValue site 3 0) act' V ∈ stgs := by
    revert hf; split
    · rename_i x act A' 
      intro hf
      cases hfo : findOwn (.warpValue x 3 0) stgs with
      | none => rw [hfo] at hf; cases hf
      | some pr =>
        rw [hfo] at hf
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl, rfl⟩ := hf
        exact ⟨act, pr.1, rfl, findOwn_mem hfo⟩
    · intro hf; cases hf
  obtain ⟨act, act', rfl, hs'⟩ := this
  refine ⟨?_, ?_⟩
  · rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (by rw [act_storer ha hs rfl i]; exact hst)]
  · rw [envR2, stgEnvs_own M₀ hwf hs', if_pos (by rw [act_storer ha hs' rfl i]; exact hst)]

theorem srcFin_eq {n : Nat} {src : Nat → Nat} {i j : Fin n} (h : src i.val = j.val) : srcFin src i = j := by
  unfold srcFin; rw [dif_pos (by rw [h]; exact j.isLt)]; exact Fin.ext h

theorem hpart_ok (hwf : stgWF stgs = true) (ha : okActs = true) (hsh : okShfl = true) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ g ∈ shfls body, ∀ (d : Reg B32) (a : Operand B32) (k : Int) (m : Operand B32),
      g.instr = .shfl .bfly d none a (.imm k) (.imm 31) m →
      ∀ i j : Fin E.ntid, j.val = i.val / 32 * 32 + (i.val % 32 ^^^ k.toNat) →
        envR2 L M₀ c i (.warpValue g.site 0 0) = envR2 L M₀ c j (.warpValue g.site 1 0) := by
  intro g hg d a k m hgi i j hj
  have h := List.all_eq_true.mp hsh g hg
  unfold shflOk at h; rw [hgi] at h; try dsimp only at h
  cases ho : findOwn (.warpValue g.site 1 0) stgs with
  | none => rw [ho] at h; cases h
  | some po =>
    cases hp : findPull (.warpValue g.site 0 0) stgs with
    | none => rw [ho, hp] at h; cases h
    | some pp =>
      obtain ⟨act, T₁⟩ := po
      obtain ⟨src, T₂⟩ := pp
      rw [ho, hp] at h
      simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨rfl, hsrc⟩ := h
      unfold envR2
      rw [stgEnvs_pull M₀ hwf (findPull_mem hp), stgEnvs_own M₀ hwf (findOwn_mem ho),
        if_pos (act_all ha (findOwn_mem ho) rfl (Or.inl ⟨rfl, rfl⟩) j)]
      congr 2
      apply srcFin_eq
      rw [hj]
      simpa [bflySrc] using hsrc i.val (List.mem_range.mpr (lt256 i))

theorem hidx_ok (hwf : stgWF stgs = true) (ha : okActs = true) (hsh : okShfl = true) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ g ∈ shfls body, ∀ (d : Reg B32) (a : Operand B32) (m : Operand B32),
      g.instr = .shfl .idx d none a (.imm 0) (.imm 31) m →
      ∀ i j : Fin E.ntid, j.val = i.val / 32 * 32 →
        envR2 L M₀ c i (.warpValue g.site 0 0) = envR2 L M₀ c j (.warpValue g.site 1 0) := by
  intro g hg d a m hgi i j hj
  have h := List.all_eq_true.mp hsh g hg
  unfold shflOk at h; rw [hgi] at h; try dsimp only at h
  cases ho : findOwn (.warpValue g.site 1 0) stgs with
  | none => rw [ho] at h; cases h
  | some po =>
    cases hp : findPull (.warpValue g.site 0 0) stgs with
    | none => rw [ho, hp] at h; cases h
    | some pp =>
      obtain ⟨act, T₁⟩ := po
      obtain ⟨src, T₂⟩ := pp
      rw [ho, hp] at h
      simp only [Bool.and_eq_true, symTermEq_iff, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨rfl, hsrc⟩ := h
      unfold envR2
      rw [stgEnvs_pull M₀ hwf (findPull_mem hp), stgEnvs_own M₀ hwf (findOwn_mem ho),
        if_pos (act_all ha (findOwn_mem ho) rfl (Or.inl ⟨rfl, rfl⟩) j)]
      congr 2
      apply srcFin_eq
      rw [hj]
      simpa [idxSrc] using hsrc i.val (List.mem_range.mpr (lt256 i))

/-! ## The designated shared values -/

/-- The (store, lane) pairs. -/
def stPairs : List ((Nat × SymTerm × SymTerm) × Nat) := stores.flatMap fun s => storers.map fun w => (s, w)

/-- The value of shared cell `q` in CTA `c`: what the (store, lane) pair whose address is `q` stores. -/
noncomputable def Dsh (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (q : Nat) : Option (Val 𝕜) :=
  match stPairs.find? (fun p => p.1.2.1.eval (ceT p.2) == some (q : ℤ)) with
  | some (s, w) => if h : w < E.ntid then envR2 L M₀ c ⟨w, h⟩ (.warpValue s.1 3 0) else none
  | none => none

theorem lookup_of_mem {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β},
    (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => by cases h
  | (k', v') :: rest, k, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.lookup]
    rcases List.mem_cons.mp h with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp
    · have hk : k ≠ k' := fun hk => hn.1 (hk ▸ List.mem_map.mpr ⟨(k, v), hm, rfl⟩)
      have : (k == k') = false := by simpa using hk
      rw [this]; exact lookup_of_mem hn.2 hm

theorem mem_storers {w : Nat} (hw : w < 256) (hs : storer w = true) : w ∈ storers :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hw, hs⟩

/-- Dsh at a storing lane's own cell for a store is what that lane stores there. -/
theorem Dsh_at (hst : okStAddr = true) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    {st : Nat × SymTerm × SymTerm} (hsm : st ∈ stores)
    (w : Fin E.ntid) (hsw : storer w.val = true) {z : ℤ} (hz : st.2.1.eval (ceT w.val) = some z)
    (q : Nat) (hq : (q : ℤ) = z) :
    Dsh L M₀ c q = envR2 L M₀ c w (.warpValue st.1 3 0) := by
  simp only [okStAddr, Bool.and_eq_true, List.all_eq_true] at hst
  obtain ⟨_, huniq⟩ := hst
  unfold Dsh
  have hmw := mem_storers (lt256 w) hsw
  have hpm : (st, w.val) ∈ stPairs := List.mem_flatMap.mpr ⟨st, hsm, List.mem_map.mpr ⟨w.val, hmw, rfl⟩⟩
  cases hf : stPairs.find? (fun p => p.1.2.1.eval (ceT p.2) == some (q : ℤ)) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf _ hpm
    simp [hz, hq] at this
  | some pr =>
    obtain ⟨st', w'⟩ := pr
    have hm' := List.mem_of_find?_eq_some hf
    have hp' := List.find?_some hf
    simp only [beq_iff_eq] at hp'
    obtain ⟨st'', hst'', hw''⟩ := List.mem_flatMap.mp hm'
    obtain ⟨w₀, hw₀, he⟩ := List.mem_map.mp hw''
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hu := huniq st'' hst'' st hsm w₀ hw₀ w.val hmw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨h1, h2⟩ | h
    · subst h2
      dsimp only
      rw [dif_pos w.isLt, h1]
    · exact absurd (by rw [hp', hz, hq]) h

theorem var_mem_of_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin L.nctaid.size} {i : Fin E.ntid}
    {x p m : Nat} {u : Val 𝕜} (h : envR2 L M₀ c i (.warpValue x p m) = some u) :
    Var.warpValue x p m ∈ stgs.map Stg.var := by
  by_contra hn
  rw [envR2, stgEnvs_other M₀ stgs _ i _ hn] at h
  simp [gridEnvV, threadEnv] at h

theorem site_of_mem (hs : okSites = true) {x p m : Nat} (h : Var.warpValue x p m ∈ stgs.map Stg.var) :
    (p = 3 → x ∈ stores.map (·.1)) ∧ (p = 2 → x ∈ loads.map (·.1)) := by
  obtain ⟨s, hsm, he⟩ := List.mem_map.mp h
  have := List.all_eq_true.mp hs s hsm
  rw [he] at this
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> subst hp <;> simpa using this

/-- The own steps of a shared store: address and value, for the storers. -/
theorem st_stages (hwf : stgWF stgs = true) (ha : okActs = true) {x : Nat} {A V : SymTerm}
    (hl : (stshOf stgs).lookup x = some (A, V)) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    envR2 L M₀ c i (.warpValue x 3 1) = (if storer i.val then A.evalVal (envR2 L M₀ c i) M₀ else none) ∧
      envR2 L M₀ c i (.warpValue x 3 0) = (if storer i.val then V.evalVal (envR2 L M₀ c i) M₀ else none) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap hl
  revert hf; split
  · rename_i x' act A'
    intro hf
    cases hfo : findOwn (.warpValue x' 3 0) stgs with
    | none => rw [hfo] at hf; cases hf
    | some pr =>
      rw [hfo] at hf
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, hV⟩ := hf
      have hs' := findOwn_mem hfo
      refine ⟨?_, ?_⟩
      · rw [envR2, stgEnvs_own M₀ hwf hs, act_storer ha hs rfl i]
      · rw [envR2, stgEnvs_own M₀ hwf hs', act_storer ha hs' rfl i, hV]
  · intro hf; cases hf

theorem hst_ok (hwf : stgWF stgs = true) (ha : okActs = true) (h1 : okOne = true) (hs : okSites = true)
    (hsa : okStAddr = true) (hv : okVars = true) (hb : okBcast = true) {L : Launch 𝕜} (hF : FixedLaunch L)
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ (i : Fin E.ntid) (g : GInstr) (t : ITy) (a : Address Space.shared.addrTy) (v : Operand B32)
      (p q : Nat), g.instr = .st .shared t .w32 a v →
      envR2 L M₀ c i (.warpValue g.site 3 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      Dsh L M₀ c q = envR2 L M₀ c i (.warpValue g.site 3 0) := by
  intro i g t a v p q _ hp hq
  rw [Launch.placeOf_of_single (cta_cluster c.val hF.cluster)] at hq
  cases hq
  have hm := var_mem_of_some hp
  obtain ⟨st, hsm, hsx⟩ := List.mem_map.mp ((site_of_mem hs hm).1 rfl)
  simp only [okOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hl : (stshOf stgs).lookup st.1 = some st.2 := lookup_of_mem h1.1 hsm
  rw [← hsx] at hp ⊢
  obtain ⟨hA, _⟩ := st_stages hwf ha hl M₀ c i
  rw [hA] at hp
  split at hp
  · rename_i hsw
    have hsome := List.all_eq_true.mp (List.all_eq_true.mp
      (by simp only [okStAddr, Bool.and_eq_true] at hsa; exact hsa.1) st hsm) i.val (mem_storers (lt256 i) hsw)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
    have hce := ceT_sound2 hwf hv hb hF M₀ c i
    rw [int_of_eval hce hz] at hp
    simp only [Option.some.injEq, Val.int.injEq] at hp
    exact Dsh_at hsa M₀ c hsm i hsw hz p hp.symm
  · cases hp

theorem hld_ok (hwf : stgWF stgs = true) (ha : okActs = true) (h1 : okOne = true) (hs : okSites = true)
    (hsa : okStAddr = true) (hl : okLd = true) (hv : okVars = true) (hb : okBcast = true) {L : Launch 𝕜}
    (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ (i : Fin E.ntid) (g : GInstr) (t : ITy) (d : Reg B32) (a : Address Space.shared.addrTy)
      (p q : Nat), g.instr = .ld .shared t .w32 d a →
      envR2 L M₀ c i (.warpValue g.site 2 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      Dsh L M₀ c q = envR2 L M₀ c i (.warpValue g.site 2 0) := by
  intro i g t d a p q _ hp hq
  rw [Launch.placeOf_of_single (cta_cluster c.val hF.cluster)] at hq
  cases hq
  have hm := var_mem_of_some hp
  obtain ⟨ld, hlm, hlx⟩ := List.mem_map.mp ((site_of_mem hs hm).2 rfl)
  simp only [okOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hll : (ldshOf stgs).lookup ld.1 = some ld.2 := lookup_of_mem h1.2 hlm
  rw [← hlx] at hp ⊢
  rw [← hldsh_ok hwf ha M₀ c i ld.1 ld.2 hll] at hp
  have hld := List.all_eq_true.mp hl ld hlm
  split at hld
  · rename_i src V hf
    obtain ⟨st, hsm, hst⟩ := List.any_eq_true.mp hld
    simp only [Bool.and_eq_true, symTermEq_iff, List.all_eq_true] at hst
    obtain ⟨rfl, hall⟩ := hst
    have hi := hall i.val (List.mem_range.mpr (lt256 i))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    obtain ⟨⟨⟨hlt, hsw⟩, hsome⟩, heq⟩ := hi
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
    have hce := ceT_sound2 hwf hv hb hF M₀ c i
    rw [int_of_eval hce hz] at hp
    simp only [Option.some.injEq, Val.int.injEq] at hp
    let w : Fin E.ntid := ⟨src i.val, hlt⟩
    have hsl : (stshOf stgs).lookup st.1 = some st.2 := lookup_of_mem h1.1 hsm
    rw [Dsh_at hsa M₀ c hsm w hsw (heq.trans hz) p hp.symm]
    rw [envR2, stgEnvs_pull M₀ hwf (findPull_mem hf), ← envR2, srcFin_eq (j := w) rfl]
    rw [(st_stages hwf ha hsl M₀ c w).2, if_pos hsw]
  · cases hld

/-! ## Facts from the kernel-decided run checks -/

def wA : SymGlobalWrite := match (res 0).writes with
  | [w, _] => w
  | _ => ⟨.const 0, .const 0, .w32, .const 0⟩

def wB : SymGlobalWrite := match (res 0).writes with
  | [_, w] => w
  | _ => ⟨.const 0, .const 0, .w32, .const 0⟩

theorem run_eq {k : Nat} (h : check k = true) : run k = some (res k) := by
  unfold check at h; unfold res
  cases hr : run k with
  | none => rw [hr] at h; cases h
  | some r => rfl

attribute [local irreducible] run res

theorem check_facts {k : Nat} (h : check k = true) :
    (res k).stvBases = [] ∧ (res k).iteGuards = [] ∧ (∀ r ∈ (res k).reads, readOkC k r = true) ∧
    (if k = 0 then (res k).writes = [wA, wB] ∧ writeOk outBase .w32 wA = true ∧ writeOk outBase2 .w64 wB = true
      else (res k).writes = []) := by
  have h' := h
  unfold check at h'
  rw [run_eq h] at h'
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hk : k = 0
  · subst hk
    simp only [if_true] at h4 ⊢
    match hws : (res 0).writes, h4 with
    | [w₁, w₂], h4 =>
      have e1 : wA = w₁ := by unfold wA; rw [hws]
      have e2 : wB = w₂ := by unfold wB; rw [hws]
      subst e1 e2
      simp only [Bool.and_eq_true] at h4
      exact ⟨rfl, h4.1, h4.2⟩
    | [], h4 => cases h4
    | [_], h4 => cases h4
    | _ :: _ :: _ :: _, h4 => cases h4
  · simp only [hk, if_false] at h4 ⊢; simpa using h4

theorem w_width {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : writeOk base ww w = true) : w.width = ww := by
  simp only [writeOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.1

theorem w_at {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : writeOk base ww w = true) {j : Nat} (hj : j < 256)
    (hc : cls j = 0) :
    w.guard.eval (ceT j) = some 1 ∧ w.addr.eval (ceT j) = some ((base + ww.bytes * (j / 128) : Nat) : ℤ) := by
  simp only [writeOk, Bool.and_eq_true, List.all_eq_true] at hw
  have h2 := hw.2 j (List.mem_range.mpr hj)
  simp only [inCls, hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

theorem wA_ok (h : check 0 = true) : writeOk outBase .w32 wA = true := ((check_facts h).2.2.2).2.1
theorem wB_ok (h : check 0 = true) : writeOk outBase2 .w64 wB = true := ((check_facts h).2.2.2).2.2

theorem cls_lt (j : Nat) : cls j = 0 ∨ cls j = 1 ∨ cls j = 2 := by
  unfold cls; split_ifs <;> simp

theorem mem_writes {h0 : check 0 = true} {h1 : check 1 = true} {h2 : check 2 = true} {i : Nat}
    {sw : SymGlobalWrite} (hsw : sw ∈ (res (cls i)).writes) : cls i = 0 ∧ (sw = wA ∨ sw = wB) := by
  rcases cls_lt i with hc | hc | hc
  · rw [hc, ((check_facts h0).2.2.2).1] at hsw
    refine ⟨hc, ?_⟩
    simpa using hsw
  · rw [hc] at hsw
    have := (check_facts h1).2.2.2
    simp only [show (1 : Nat) ≠ 0 by decide, if_false] at this
    rw [this] at hsw; cases hsw
  · rw [hc] at hsw
    have := (check_facts h2).2.2.2
    simp only [show (2 : Nat) ≠ 0 by decide, if_false] at this
    rw [this] at hsw; cases hsw

theorem w_runsAt {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : writeOk base ww w = true)
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : cls i = 0) (hce : ConcSound (ceT i) envV M₀) {a : Nat}
    (hr : w.RunsAt envV M₀ a) : a = base + ww.bytes * (i / 128) := by
  obtain ⟨_, ha, _⟩ := hr
  rw [int_of_eval hce (w_at hw hi hc).2] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  exact_mod_cast ha.symm

theorem w_runs {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : writeOk base ww w = true)
    (hb4 : base % ww.bytes = 0)
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : cls i = 0) (hce : ConcSound (ceT i) envV M₀) :
    w.RunsAt envV M₀ (base + ww.bytes * (i / 128)) := by
  refine ⟨int_of_eval hce (w_at hw hi hc).1, int_of_eval hce (w_at hw hi hc).2, ?_⟩
  rw [w_width hw, Nat.add_mul_mod_self_left]; exact hb4

theorem read_below {k : Nat} (h : check k = true) {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : inCls k i = true) (hce : ConcSound (ceT i) envV M₀) {a_r : Nat} {w_r : Width}
    (hR : readsFootprint envV M₀ (res k).reads a_r w_r) : a_r + w_r.bytes + 8 ≤ outBase := by
  obtain ⟨sr, hsr, hg, ha, hw, _⟩ := hR
  have hok := List.all_eq_true.mp ((check_facts h).2.2.1 sr hsr) i (List.mem_range.mpr hi)
  simp only [hc, Bool.not_true, Bool.false_or] at hok
  split at hok
  · rename_i hge
    split at hok
    · rename_i a0 ha0
      rw [int_of_eval hce ha0] at ha
      simp only [Option.some.injEq, Val.int.injEq] at ha
      have h2 := of_decide_eq_true hok
      rw [hw] at h2
      have : ((a_r + w_r.bytes + 8 : Nat) : ℤ) ≤ outBase := by push_cast; rw [← ha]; exact h2.2
      exact_mod_cast this
    · cases hok
  · rename_i g hge hne
    rw [int_of_eval hce hne] at hg
    simp only [Option.some.injEq, Val.int.injEq] at hg
    exact absurd hg hge
  · cases hok

end Sol.MN
