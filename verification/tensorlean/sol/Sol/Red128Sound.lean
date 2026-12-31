import Sol.Red128Run
import Sol.PathGridShL
import Sol.RowSumTheorem
import Mathlib.Data.List.GetD

/-!
# Reductions with a 128-lane team per row: what the kernel-decided checks imply

The valuations (`envR2`: the grid's, extended by the recorded exchange steps), the designated shared
values (`Dsh`: what each shared cell holds), the hypotheses of the grid theorem, and the theorem
`Kernel.fixed_launch`: every finished run on the fixed launch leaves the kernel's own final terms in
the output cells and changes nothing else. Each reduction decides the checks (`Kernel.Ok`) in its
own `*Check*` modules.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv Sol.WarpEnv2

namespace Sol.Red128

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

namespace Kernel
variable (K : Kernel)

/-- A term that uses every integer parameter as an integer, so that `E` marks them as integer parameters. -/
def paramSum : SymTerm :=
  (K.ps.filter (·.2.2)).foldr (fun p t => .app2 (.ibin .add ⟨.b, .w64⟩) (.var (.param p.1 p.2.1)) t) (.const 0)

def E : KernelSummary :=
  { ntid := 256, params := K.ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := K.paramSum }] }

/-- The launch: one CTA of 256 threads, one cluster, and the parameter values `pval`. -/
structure FixedLaunch (L : Launch 𝕜) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨1, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  param : ∀ off w z, K.pval off w = some z → MemRead.load L.param off w = some (.int z)

/-- Every parameter has a value that fits its width. -/
def okParams : Bool := K.E.params.all fun p => match K.pval p.1 p.2 with
  | some z => decide (0 ≤ z ∧ z < 2 ^ p.2.bits)
  | none => false

variable {K}

theorem launchFits (hpar : K.okParams = true) {L : Launch 𝕜} (hF : K.FixedLaunch L) : K.E.LaunchFits block L := by
  refine ⟨hF.ntid, rfl, by rw [hF.nctaid]; decide, by rw [hF.nctaid]; decide,
    by rw [hF.nctaid]; decide, fun p hp => Or.inl ?_⟩
  have h := List.all_eq_true.mp hpar p hp
  cases hv : K.pval p.1 p.2 with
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

theorem nctaid_size {L : Launch 𝕜} (hF : K.FixedLaunch L) : L.nctaid.size = 1 := by rw [hF.nctaid]; rfl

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

variable (K)

/-- The shared stores (site, address, value) and loads (site, address). -/
def stores : List (Nat × SymTerm × SymTerm) := stshOf K.stgs

def loads : List (Nat × SymTerm) := ldshOf K.stgs

/-! The kernel-decided facts about the steps, one check each. -/

def okVars : Bool := K.stgs.all fun s => match s.var with | .warpValue .. => true | _ => false

def okBcast : Bool := match findPull (.warpValue K.bcast 0 0) K.stgs with
  | some (_, T) => symTermEq T (.const 0)
  | none => false

def okActs : Bool := K.stgs.all fun s => match s with
  | .own (.warpValue _ 1 0) act _ => (List.range 256).all act
  | .own (.warpValue _ 2 1) act _ => (List.range 256).all act
  | .own (.warpValue _ 3 _) act _ => (List.range 256).all fun t => act t == storer t
  | .own (.warpValue _ 4 _) act _ => (List.range 256).all act
  | _ => true

def okSites : Bool := K.stgs.all fun s => match s.var with
  | .warpValue x 3 _ => (K.stores.map (·.1)).contains x
  | .warpValue x 2 _ => (K.loads.map (·.1)).contains x
  | _ => true

/-- No site has two stores or two loads. -/
def okOne : Bool := decide (K.stores.map (·.1)).Nodup && decide (K.loads.map (·.1)).Nodup

/-- Every store's address is known at every storing lane, and no two (store, lane) pairs share a cell. -/
def okStAddr : Bool :=
  K.stores.all (fun s => storers.all fun w => (s.2.1.eval (K.ceT w)).isSome) &&
  K.stores.all (fun s₁ => K.stores.all fun s₂ => storers.all fun w₁ => storers.all fun w₂ =>
    (s₁.1 == s₂.1 && w₁ == w₂) || s₁.2.1.eval (K.ceT w₁) != s₂.2.1.eval (K.ceT w₂))

/-- Each load pulls one store's value from the lane whose cell it reads. -/
def okLd : Bool := K.loads.all fun l => match findPull (.warpValue l.1 2 0) K.stgs with
  | some (src, V) => K.stores.any fun s => symTermEq V s.2.2 && (List.range 256).all fun t =>
      decide (src t < 256) && storer (src t) && (l.2.eval (K.ceT t)).isSome &&
      s.2.1.eval (K.ceT (src t)) == l.2.eval (K.ceT t)
  | none => false

def shflOk (g : GInstr) : Bool := match g.instr with
  | .shfl .bfly _ none _ (.imm k) (.imm 31) _ =>
    match findOwn (.warpValue g.site 1 0) K.stgs, findPull (.warpValue g.site 0 0) K.stgs with
    | some (_, T₁), some (src, T₂) => symTermEq T₁ T₂ && (List.range 256).all fun t => src t == bflySrc k.toNat t
    | _, _ => false
  | .shfl .idx _ none _ (.imm 0) (.imm 31) _ =>
    match findOwn (.warpValue g.site 1 0) K.stgs, findPull (.warpValue g.site 0 0) K.stgs with
    | some (_, T₁), some (src, T₂) => symTermEq T₁ T₂ && (List.range 256).all fun t => src t == idxSrc t
    | _, _ => false
  | _ => true

def okShfl : Bool := (shfls K.body).all K.shflOk

attribute [local irreducible] stgs

/-! ## The valuations -/

/-- Each thread's valuation: the grid's, extended by the recorded exchange steps. -/
noncomputable def envR2 (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    Fin K.E.ntid → Var → Option (Val 𝕜) :=
  stgEnvs M₀ K.stgs (gridEnvV L K.E.ntid c)

variable {K}

theorem envR2_extends (hv : K.okVars = true) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (i : Fin K.E.ntid) : EnvExtends L K.E.ntid c i (K.envR2 L M₀ c i) := by
  intro v hnv
  apply stgEnvs_other
  intro hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  have := List.all_eq_true.mp hv s hs
  split at this
  · rename_i a b c' he; exact hnv a b c' he
  · cases this

theorem bcast_val (hwf : stgWF K.stgs = true) (hb : K.okBcast = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) :
    K.envR2 L M₀ c i (.warpValue K.bcast 0 0) = some (.int 0) := by
  unfold okBcast at hb
  split at hb
  · rename_i src T hf
    rw [symTermEq_iff] at hb; subst hb
    have := stgEnvs_pull M₀ hwf (findPull_mem hf) (gridEnvV L K.E.ntid c) i
    rw [envR2, this]; rfl
  · cases hb

set_option maxRecDepth 20000 in
theorem ceT_sound2 (hwf : stgWF K.stgs = true) (hv : K.okVars = true) (hb : K.okBcast = true)
    {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin K.E.ntid) :
    ConcSound (K.ceT i.val) (K.envR2 L M₀ c i) M₀ := by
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
      | (split_ifs at h with hs; simp only [Option.some.injEq] at h; subst h hs; exact bcast_val hwf hb M₀ c i)
      | (rw [hext _ (by intros; simp)]; simp only [gridEnvV, threadEnv]; exact hF.param _ _ _ h)
      | (simp only [Option.some.injEq] at h; subst h
         rw [hext _ (by intros; simp)]
         simp [gridEnvV, threadEnv, Dim3.pos, hF.nctaid, hc, Launch.sreg])

theorem ceL_sub {t : Nat} {x : Var} {z : ℤ} (h : K.ceL x = some z) : K.ceT t x = some z := by
  unfold ceT; split
  · simp [ceL] at h
  · exact h

theorem int_of_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hce : ConcSound (K.ceT i) envV M₀) {t : SymTerm} {z : ℤ} (h : t.eval (K.ceT i) = some z) :
    t.evalVal envV M₀ = some (.int z) := SymTerm.evalVal_of_eval M₀ hce.var hce.cell t h

theorem uniConst_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (K.ceT i) envV M₀) : RegMapSound K.uniConst envV M₀ := by
  intro τ t v hr
  unfold uniConst
  split
  · exact hr
  · split
    · rename_i z hz
      split
      · rename_i hall
        have hzi : t.eval (K.ceT i) = some z := by
          have := List.all_eq_true.mp hall i (mem_lanes hi)
          simpa using this
        exact readsVal_const_of_eval hr (SymTerm.evalVal_of_eval M₀ hce.var hce.cell t hzi)
      · exact hr
    · exact hr

theorem rmR_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (K.ceT i) envV M₀) : RegMapSound K.rmR envV M₀ := by
  have h1 : ConcSound K.ceL envV M₀ :=
    ⟨fun x z h => hce.var x z (ceL_sub h), fun a w z h => by simp [ceL] at h⟩
  exact regMapSound_comp (regMapSound_concTerm h1) (uniConst_sound hi hce)

theorem decC_sound {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat} (hi : i < 256)
    (hce : ConcSound (K.ceT i) envV M₀) :
    ∀ g b, K.decC (cls i) g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decC at h
  cases hb0 : K.decOf (rep (cls i)) g with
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

theorem lt256 (i : Fin K.E.ntid) : i.val < 256 := i.isLt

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

theorem act_all (ha : K.okActs = true) {s : Stg} (hs : s ∈ K.stgs) {x p m : Nat} {act : Nat → Bool} {T : SymTerm}
    (he : s = .own (.warpValue x p m) act T) (hpm : (p = 1 ∧ m = 0) ∨ (p = 2 ∧ m = 1) ∨ p = 4) (i : Fin K.E.ntid) :
    act i.val = true := by
  have := List.all_eq_true.mp ha s hs
  subst he
  rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;>
    simpa using List.all_eq_true.mp this i.val (List.mem_range.mpr (lt256 i))

theorem act_storer (ha : K.okActs = true) {s : Stg} (hs : s ∈ K.stgs) {x m : Nat} {act : Nat → Bool} {T : SymTerm}
    (he : s = .own (.warpValue x 3 m) act T) (i : Fin K.E.ntid) : act i.val = storer i.val := by
  have := List.all_eq_true.mp ha s hs
  subst he
  have h2 := List.all_eq_true.mp this i.val (List.mem_range.mpr (lt256 i))
  simpa using h2

/-- The named values: each pairs a term with the variable an every-lane step gives its value. -/
theorem lets_val (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) :
    ∀ T v, (T, v) ∈ letsOf K.stgs → K.envR2 L M₀ c i v = T.evalVal (K.envR2 L M₀ c i) M₀ := by
  intro T v hm
  obtain ⟨s, hs, hf⟩ := List.mem_filterMap.mp hm
  have : ∃ x m act, s = .own (.warpValue x 4 m) act T ∧ v = .warpValue x 4 m := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, _, _, rfl, rfl⟩
    · intro hf; cases hf
  obtain ⟨x, m, act, rfl, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inr (Or.inr rfl)) i)]

theorem rmL_sound (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) (hce : ConcSound (K.ceT i.val) (K.envR2 L M₀ c i) M₀) :
    RegMapSound K.rmL (K.envR2 L M₀ c i) M₀ := by
  unfold rmL
  split_ifs
  · exact regMapSound_comp (rmR_sound i.isLt hce) (Sol.letRep_sound (lets_val hwf ha M₀ c i))
  · exact rmR_sound i.isLt hce

theorem hshfl_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) (site : Nat) (T : SymTerm)
    (h : (shflsOf K.stgs).lookup site = some T) :
    T.evalVal (K.envR2 L M₀ c i) M₀ = K.envR2 L M₀ c i (.warpValue site 1 0) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act, s = .own (.warpValue site 1 0) act T := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, rfl⟩
    · intro hf; cases hf
  obtain ⟨act, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inl ⟨rfl, rfl⟩) i)]

theorem hldsh_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) (site : Nat) (A : SymTerm)
    (h : (ldshOf K.stgs).lookup site = some A) :
    A.evalVal (K.envR2 L M₀ c i) M₀ = K.envR2 L M₀ c i (.warpValue site 2 1) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act, s = .own (.warpValue site 2 1) act A := by
    revert hf; split
    · intro hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, rfl⟩
    · intro hf; cases hf
  obtain ⟨act, rfl⟩ := this
  rw [envR2, stgEnvs_own M₀ hwf hs, if_pos (act_all ha hs rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) i)]

theorem hstsh_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin K.E.ntid) (hst : storer i.val = true) (site : Nat) (A V : SymTerm)
    (h : (stshOf K.stgs).lookup site = some (A, V)) :
    A.evalVal (K.envR2 L M₀ c i) M₀ = K.envR2 L M₀ c i (.warpValue site 3 1) ∧
      V.evalVal (K.envR2 L M₀ c i) M₀ = K.envR2 L M₀ c i (.warpValue site 3 0) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap h
  have : ∃ act act', s = .own (.warpValue site 3 1) act A ∧
      Stg.own (.warpValue site 3 0) act' V ∈ K.stgs := by
    revert hf; split
    · rename_i x act A' 
      intro hf
      cases hfo : findOwn (.warpValue x 3 0) K.stgs with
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

theorem hpart_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) (hsh : K.okShfl = true) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ g ∈ shfls K.body, ∀ (d : Reg B32) (a : Operand B32) (k : Int) (m : Operand B32),
      g.instr = .shfl .bfly d none a (.imm k) (.imm 31) m →
      ∀ i j : Fin K.E.ntid, j.val = i.val / 32 * 32 + (i.val % 32 ^^^ k.toNat) →
        K.envR2 L M₀ c i (.warpValue g.site 0 0) = K.envR2 L M₀ c j (.warpValue g.site 1 0) := by
  intro g hg d a k m hgi i j hj
  have h := List.all_eq_true.mp hsh g hg
  unfold shflOk at h; rw [hgi] at h; try dsimp only at h
  cases ho : findOwn (.warpValue g.site 1 0) K.stgs with
  | none => rw [ho] at h; cases h
  | some po =>
    cases hp : findPull (.warpValue g.site 0 0) K.stgs with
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

theorem hidx_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) (hsh : K.okShfl = true) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ g ∈ shfls K.body, ∀ (d : Reg B32) (a : Operand B32) (m : Operand B32),
      g.instr = .shfl .idx d none a (.imm 0) (.imm 31) m →
      ∀ i j : Fin K.E.ntid, j.val = i.val / 32 * 32 →
        K.envR2 L M₀ c i (.warpValue g.site 0 0) = K.envR2 L M₀ c j (.warpValue g.site 1 0) := by
  intro g hg d a m hgi i j hj
  have h := List.all_eq_true.mp hsh g hg
  unfold shflOk at h; rw [hgi] at h; try dsimp only at h
  cases ho : findOwn (.warpValue g.site 1 0) K.stgs with
  | none => rw [ho] at h; cases h
  | some po =>
    cases hp : findPull (.warpValue g.site 0 0) K.stgs with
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

variable (K)

/-! ## The designated shared values -/

/-- The (store, lane) pairs. -/
def stPairs : List ((Nat × SymTerm × SymTerm) × Nat) := K.stores.flatMap fun s => storers.map fun w => (s, w)

/-- The value of shared cell `q` in CTA `c`: what the (store, lane) pair whose address is `q` stores. -/
noncomputable def Dsh (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (q : Nat) : Option (Val 𝕜) :=
  match K.stPairs.find? (fun p => p.1.2.1.eval (K.ceT p.2) == some (q : ℤ)) with
  | some (s, w) => if h : w < K.E.ntid then K.envR2 L M₀ c ⟨w, h⟩ (.warpValue s.1 3 0) else none
  | none => none

variable {K}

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
theorem Dsh_at (hst : K.okStAddr = true) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    {st : Nat × SymTerm × SymTerm} (hsm : st ∈ K.stores)
    (w : Fin K.E.ntid) (hsw : storer w.val = true) {z : ℤ} (hz : st.2.1.eval (K.ceT w.val) = some z)
    (q : Nat) (hq : (q : ℤ) = z) :
    K.Dsh L M₀ c q = K.envR2 L M₀ c w (.warpValue st.1 3 0) := by
  simp only [okStAddr, Bool.and_eq_true, List.all_eq_true] at hst
  obtain ⟨_, huniq⟩ := hst
  unfold Dsh
  have hmw := mem_storers (lt256 w) hsw
  have hpm : (st, w.val) ∈ K.stPairs := List.mem_flatMap.mpr ⟨st, hsm, List.mem_map.mpr ⟨w.val, hmw, rfl⟩⟩
  cases hf : K.stPairs.find? (fun p => p.1.2.1.eval (K.ceT p.2) == some (q : ℤ)) with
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

theorem var_mem_of_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin L.nctaid.size} {i : Fin K.E.ntid}
    {x p m : Nat} {u : Val 𝕜} (h : K.envR2 L M₀ c i (.warpValue x p m) = some u) :
    Var.warpValue x p m ∈ K.stgs.map Stg.var := by
  by_contra hn
  rw [envR2, stgEnvs_other M₀ K.stgs _ i _ hn] at h
  simp [gridEnvV, threadEnv] at h

theorem site_of_mem (hs : K.okSites = true) {x p m : Nat} (h : Var.warpValue x p m ∈ K.stgs.map Stg.var) :
    (p = 3 → x ∈ K.stores.map (·.1)) ∧ (p = 2 → x ∈ K.loads.map (·.1)) := by
  obtain ⟨s, hsm, he⟩ := List.mem_map.mp h
  have := List.all_eq_true.mp hs s hsm
  rw [he] at this
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> subst hp <;> simpa using this

/-- The own steps of a shared store: address and value, for the storers. -/
theorem st_stages (hwf : stgWF K.stgs = true) (ha : K.okActs = true) {x : Nat} {A V : SymTerm}
    (hl : (stshOf K.stgs).lookup x = some (A, V)) {L : Launch 𝕜}
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin K.E.ntid) :
    K.envR2 L M₀ c i (.warpValue x 3 1) = (if storer i.val then A.evalVal (K.envR2 L M₀ c i) M₀ else none) ∧
      K.envR2 L M₀ c i (.warpValue x 3 0) = (if storer i.val then V.evalVal (K.envR2 L M₀ c i) M₀ else none) := by
  obtain ⟨s, hs, hf⟩ := lookup_filterMap hl
  revert hf; split
  · rename_i x' act A'
    intro hf
    cases hfo : findOwn (.warpValue x' 3 0) K.stgs with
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

theorem hst_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) (h1 : K.okOne = true) (hs : K.okSites = true)
    (hsa : K.okStAddr = true) (hv : K.okVars = true) (hb : K.okBcast = true) {L : Launch 𝕜} (hF : K.FixedLaunch L)
    (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ (i : Fin K.E.ntid) (g : GInstr) (t : ITy) (a : Address Space.shared.addrTy) (v : Operand B32)
      (p q : Nat), g.instr = .st .shared t .w32 a v →
      K.envR2 L M₀ c i (.warpValue g.site 3 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      K.Dsh L M₀ c q = K.envR2 L M₀ c i (.warpValue g.site 3 0) := by
  intro i g t a v p q _ hp hq
  rw [Launch.placeOf_of_single (cta_cluster c.val hF.cluster)] at hq
  cases hq
  have hm := var_mem_of_some hp
  obtain ⟨st, hsm, hsx⟩ := List.mem_map.mp ((site_of_mem hs hm).1 rfl)
  simp only [okOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hl : (stshOf K.stgs).lookup st.1 = some st.2 := lookup_of_mem h1.1 hsm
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

theorem hld_ok (hwf : stgWF K.stgs = true) (ha : K.okActs = true) (h1 : K.okOne = true) (hs : K.okSites = true)
    (hsa : K.okStAddr = true) (hl : K.okLd = true) (hv : K.okVars = true) (hb : K.okBcast = true) {L : Launch 𝕜}
    (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ (i : Fin K.E.ntid) (g : GInstr) (t : ITy) (d : Reg B32) (a : Address Space.shared.addrTy)
      (p q : Nat), g.instr = .ld .shared t .w32 d a →
      K.envR2 L M₀ c i (.warpValue g.site 2 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      K.Dsh L M₀ c q = K.envR2 L M₀ c i (.warpValue g.site 2 0) := by
  intro i g t d a p q _ hp hq
  rw [Launch.placeOf_of_single (cta_cluster c.val hF.cluster)] at hq
  cases hq
  have hm := var_mem_of_some hp
  obtain ⟨ld, hlm, hlx⟩ := List.mem_map.mp ((site_of_mem hs hm).2 rfl)
  simp only [okOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hll : (ldshOf K.stgs).lookup ld.1 = some ld.2 := lookup_of_mem h1.2 hlm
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
    let w : Fin K.E.ntid := ⟨src i.val, hlt⟩
    have hsl : (stshOf K.stgs).lookup st.1 = some st.2 := lookup_of_mem h1.1 hsm
    rw [Dsh_at hsa M₀ c hsm w hsw (heq.trans hz) p hp.symm]
    rw [envR2, stgEnvs_pull M₀ hwf (findPull_mem hf), ← envR2, srcFin_eq (j := w) rfl]
    rw [(st_stages hwf ha hsl M₀ c w).2, if_pos hsw]
  · cases hld

/-! ## Facts from the kernel-decided run checks -/

theorem run_eq {k : Nat} (h : K.check k = true) : K.run k = some (K.res k) := by
  unfold check at h; unfold res
  cases hr : K.run k with
  | none => rw [hr] at h; cases h
  | some r => rfl

attribute [local irreducible] run res

theorem check_facts {k : Nat} (h : K.check k = true) :
    (K.res k).stvBases = [] ∧ (K.res k).iteGuards = [] ∧ (∀ r ∈ (K.res k).reads, K.readOkC k r = true) ∧
    (if k = 0 then (K.res 0).writes.length = K.outs.length ∧
        ∀ n (hn : n < K.outs.length), K.writeOk (K.outs[n]).1 (K.outs[n]).2 (K.out n) = true
      else (K.res k).writes = []) := by
  have h' := h
  unfold check at h'
  rw [run_eq h] at h'
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hk : k = 0
  · subst hk
    simp only [if_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h4 ⊢
    obtain ⟨hlen, hall⟩ := h4
    refine ⟨hlen, fun n hn => ?_⟩
    have hn' : n < (K.res 0).writes.length := by omega
    have := hall ((K.res 0).writes[n], K.outs[n]) (List.mem_iff_getElem.mpr
      ⟨n, by rw [List.length_zip]; omega, List.getElem_zip⟩)
    unfold out
    rwa [List.getD_eq_getElem _ _ hn']
  · simp only [hk, if_false] at h4 ⊢; simpa using h4

theorem w_width {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : K.writeOk base ww w = true) : w.width = ww := by
  simp only [writeOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.1

theorem w_at {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : K.writeOk base ww w = true) {j : Nat} (hj : j < 256)
    (hc : cls j = 0) :
    w.guard.eval (K.ceT j) = some 1 ∧ w.addr.eval (K.ceT j) = some ((base + ww.bytes * (j / 128) : Nat) : ℤ) := by
  simp only [writeOk, Bool.and_eq_true, List.all_eq_true] at hw
  have h2 := hw.2 j (List.mem_range.mpr hj)
  simp only [inCls, hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

theorem cls_lt (j : Nat) : cls j = 0 ∨ cls j = 1 ∨ cls j = 2 := by
  unfold cls; split_ifs <;> simp

/-- Every write is lane 0 of a team writing one of the outputs. -/
theorem mem_writes (h0 : K.check 0 = true) (h1 : K.check 1 = true) (h2 : K.check 2 = true) {i : Nat}
    {sw : SymGlobalWrite} (hsw : sw ∈ (K.res (cls i)).writes) :
    cls i = 0 ∧ ∃ n, ∃ hn : n < K.outs.length, sw = K.out n ∧ K.writeOk (K.outs[n]).1 (K.outs[n]).2 sw = true := by
  rcases cls_lt i with hc | hc | hc
  · obtain ⟨hlen, hall⟩ := (check_facts h0).2.2.2
    rw [hc] at hsw
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hsw
    have e : (K.res 0).writes[n] = K.out n := by unfold out; rw [List.getD_eq_getElem _ _ hn]
    exact ⟨hc, n, by omega, e, by rw [e]; exact hall n (by omega)⟩
  · rw [hc, show (K.res 1).writes = [] from (check_facts h1).2.2.2] at hsw; cases hsw
  · rw [hc, show (K.res 2).writes = [] from (check_facts h2).2.2.2] at hsw; cases hsw

theorem w_runsAt {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : K.writeOk base ww w = true)
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : cls i = 0) (hce : ConcSound (K.ceT i) envV M₀) {a : Nat}
    (hr : w.RunsAt envV M₀ a) : a = base + ww.bytes * (i / 128) := by
  obtain ⟨_, ha, _⟩ := hr
  rw [int_of_eval hce (w_at hw hi hc).2] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  exact_mod_cast ha.symm

theorem w_runs {base : Nat} {ww : Width} {w : SymGlobalWrite} (hw : K.writeOk base ww w = true)
    (hb4 : base % ww.bytes = 0)
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : cls i = 0) (hce : ConcSound (K.ceT i) envV M₀) :
    w.RunsAt envV M₀ (base + ww.bytes * (i / 128)) := by
  refine ⟨int_of_eval hce (w_at hw hi hc).1, int_of_eval hce (w_at hw hi hc).2, ?_⟩
  rw [w_width hw, Nat.add_mul_mod_self_left]; exact hb4

theorem read_below {k : Nat} (h : K.check k = true) {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {i : Nat}
    (hi : i < 256) (hc : inCls k i = true) (hce : ConcSound (K.ceT i) envV M₀) {a_r : Nat} {w_r : Width}
    (hR : readsFootprint envV M₀ (K.res k).reads a_r w_r) : a_r + w_r.bytes + 8 ≤ 65536 := by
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
      have : ((a_r + w_r.bytes + 8 : Nat) : ℤ) ≤ 65536 := by push_cast; rw [← ha]; exact h2.2
      exact_mod_cast this
    · cases hok
  · rename_i g hge hne
    rw [int_of_eval hce hne] at hg
    simp only [Option.some.injEq, Val.int.injEq] at hg
    exact absurd hg hge
  · cases hok


/-! ## The theorem -/

/-- What each reduction decides for its kernel: the steps are well formed and match the body's shuffles
and shared accesses, the runs of the three lane classes pass `check`, and the outputs lie past the
reads, aligned and 8 bytes apart. -/
structure Ok (K : Kernel) : Prop where
  steps : stgWF K.stgs = true ∧ K.okVars = true ∧ K.okBcast = true ∧ K.okActs = true ∧
    K.okSites = true ∧ K.okOne = true ∧ K.okStAddr = true ∧ K.okLd = true ∧ K.okShfl = true
  body : contOK [K.body] = true ∧ collOK2 K.body = true
  check_0 : K.check 0 = true
  check_1 : K.check 1 = true
  check_2 : K.check 2 = true
  ps : ParamSpecsValid K.E K.ps
  params : K.okParams = true
  outs : ∀ n (hn : n < K.outs.length), 65536 ≤ (K.outs[n]).1 ∧ (K.outs[n]).1 % (K.outs[n]).2.bytes = 0 ∧
    (K.outs[n]).2.bytes ≤ 8 ∧
    ∀ m (hm : m < K.outs.length), m < n → (K.outs[m]).1 + 2 * (K.outs[m]).2.bytes ≤ (K.outs[n]).1

theorem cls_zero {i : Nat} (h : cls i = 0) : i % 128 = 0 := by
  unfold cls at h; split_ifs at h with h1 <;> simp_all

theorem storer_of_cls {i : Nat} (h : cls i ≠ 2) : storer i = true := by
  unfold cls at h; unfold storer
  split_ifs at h with h1 h2 <;> simp_all <;> omega

theorem Ok.check_cls (hK : K.Ok) (i : Nat) : K.check (cls i) = true := by
  rcases cls_lt i with h | h | h <;> rw [h]
  exacts [hK.check_0, hK.check_1, hK.check_2]

theorem width_pos (w : Width) : 1 ≤ w.bytes := by cases w <;> decide

def c0 {L : Launch 𝕜} (hF : K.FixedLaunch L) : Fin L.nctaid.size := ⟨0, by rw [nctaid_size hF]; decide⟩

/-- **Any reduction whose checks pass, on the fixed launch.** For every row `r < 2` and output `n`, the
output's row-`r` cell ends with the value of the kernel's final term for lane 0 of team `r`, evaluated
in the valuation that gives each shuffle the value its source lane sent and each shared load the value
the storing lane stored. Memory more than 8 bytes away from the outputs is unchanged.

Assumptions: the launch's parameters hold the values in `pval`; the initial memory's cells are
disjoint, at most 8 bytes, and hold values that fit their width. -/
theorem fixed_launch (hK : K.Ok) (L : Launch 𝕜) (hF : K.FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin K.E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size K.E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init K.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat) (hr : r < 2) (n : Nat) (hn : n < K.outs.length), ∃ v,
      g_f.global.rd ((K.outs[n]).1 + (K.outs[n]).2.bytes * r) = some ⟨(K.outs[n]).2, v⟩ ∧
      ∀ u, (K.out n).val.evalVal (K.envR2 L M₀ (c0 hF) ⟨128 * r, by show _ < 256; omega⟩) M₀ = some u →
        Val.Agree (K.outs[n]).2 u v) ∧
    (∀ a : Nat, (∀ o ∈ K.outs, a + 8 ≤ o.1 ∨ o.1 + 2 * o.2.bytes + 8 ≤ a) → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hwf, hv, hb, ha, hs, h1, hsa, hl, hsh⟩ := hK.steps
  have hiN : ∀ i : Fin K.E.ntid, i.val < 256 := fun i => i.isLt
  have hce : ∀ c (i : Fin K.E.ntid), ConcSound (K.ceT i.val) (K.envR2 L M₀ c i) M₀ :=
    fun c i => ceT_sound2 hwf hv hb hF M₀ c i
  -- where a write lands: output `n`, row `i / 128`
  have at_ : ∀ {c : Fin L.nctaid.size} {i : Fin K.E.ntid} {sw : SymGlobalWrite} {a : Nat},
      sw ∈ (K.res (cls i.val)).writes → sw.RunsAt (K.envR2 L M₀ c i) M₀ a →
      i.val % 128 = 0 ∧ ∃ n, ∃ hn : n < K.outs.length, sw = K.out n ∧ sw.width = (K.outs[n]).2 ∧
        a = (K.outs[n]).1 + (K.outs[n]).2.bytes * (i.val / 128) := by
    intro c i sw a hsw hrw
    obtain ⟨hc, n, hn, e, hok⟩ := mem_writes hK.check_0 hK.check_1 hK.check_2 hsw
    exact ⟨cls_zero hc, n, hn, e, w_width hok, w_runsAt hok (hiN i) hc (hce c i) hrw⟩
  -- rows of two outputs don't meet
  have apart : ∀ {n m : Nat} (hn : n < K.outs.length) (hm : m < K.outs.length) {r s a b : Nat}, r < 2 → s < 2 →
      a = (K.outs[n]).1 + (K.outs[n]).2.bytes * r → b = (K.outs[m]).1 + (K.outs[m]).2.bytes * s →
      a < b + (K.outs[m]).2.bytes → b < a + (K.outs[n]).2.bytes → n = m ∧ r = s := by
    intro n m hn hm r s a b hr hs ea eb hab hba
    have pn := width_pos (K.outs[n]).2
    have pm := width_pos (K.outs[m]).2
    rcases lt_trichotomy n m with h | rfl | h
    · have := (hK.outs m hm).2.2.2 n hn h
      interval_cases r <;> interval_cases s <;> omega
    · refine ⟨rfl, ?_⟩
      interval_cases r <;> interval_cases s <;> omega
    · have := (hK.outs n hn).2.2.2 m hm h
      interval_cases r <;> interval_cases s <;> omega
  have row : ∀ i : Fin K.E.ntid, i.val / 128 < 2 := fun i => by have := hiN i; omega
  have main := Sol.pathExecL_grid_finalMem_sh 4 (block := block) (ps := K.ps) (body := K.body)
    (fun _ i => K.DC (cls i.val)) (fun c => K.Dsh L M₀ c)
    (fun c => K.envR2 L M₀ c) (fun _ _ => K.rmL) (fun _ i => K.decC (cls i.val)) (fun _ i => K.res (cls i.val))
    hK.ps (launchFits hK.params hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide)
    hK.body.1 hK.body.2
    (fun c i => envR2_extends hv M₀ c i)
    (fun c i site T h => hshfl_ok hwf ha M₀ c i site T h)
    (fun c i site A h => hldsh_ok hwf ha M₀ c i site A h)
    (fun c i site A V h => by
      unfold DC at h
      split_ifs at h with hk
      · simp at h
      · exact hstsh_ok hwf ha M₀ c i (storer_of_cls hk) site A V h)
    (fun c => hpart_ok hwf ha hsh M₀ c)
    (fun c => hidx_ok hwf ha hsh M₀ c)
    (fun c => hst_ok hwf ha h1 hs hsa hv hb hF M₀ c)
    (fun c => hld_ok hwf ha h1 hs hsa hl hv hb hF M₀ c)
    (fun c i => rmL_sound hwf ha M₀ c i (hce c i))
    (fun c i => decC_sound (hiN i) (hce c i))
    (fun c i => by have h := run_eq (hK.check_cls i.val); unfold run at h; exact h)
    (fun c i a w _ v hv => hfit a w v hv)
    (fun c i b hb => by rw [(check_facts (hK.check_cls _)).1] at hb; cases hb)
    (fun c i g hg => by rw [(check_facts (hK.check_cls _)).2.1] at hg; cases hg)
    regs hdisj hle8
    (by
      intro c₁ i₁ sw a_w hsw hrw c₂ i₂ a_r w_r hR
      obtain ⟨-, n, hn, -, hw, haw⟩ := at_ hsw hrw
      have hb := read_below (hK.check_cls _) (hiN i₂) (by simp [inCls]) (hce c₂ i₂) hR
      have ho := (hK.outs n hn).1
      refine ⟨Or.inr (by omega), fun y cl hy hov => ?_⟩
      have h8 := hle8 y cl hy
      rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
      omega)
    (by
      intro c₁ i₁ sw₁ a₁ h₁ hr₁ c₂ i₂ sw₂ a₂ h₂ hr₂ hov
      obtain ⟨m₁, n₁, hn₁, e₁, w₁, ha₁⟩ := at_ h₁ hr₁
      obtain ⟨m₂, n₂, hn₂, e₂, w₂, ha₂⟩ := at_ h₂ hr₂
      rw [w₁, w₂] at hov
      obtain ⟨rfl, hr⟩ := apart hn₁ hn₂ (row i₁) (row i₂) ha₁ ha₂ (by omega) (by omega)
      exact ⟨by rw [ha₁, ha₂, hr], by rw [w₁, w₂]⟩)
    (fun c i sw hsw => by
      obtain ⟨-, n, hn, -, hw⟩ := mem_writes hK.check_0 hK.check_1 hK.check_2 hsw
      rw [w_width hw]; exact (hK.outs n hn).2.2.1)
    hrun hfin
  obtain ⟨_, hvals, hframe⟩ := main
  refine ⟨fun r hr n hn => ?_, fun a ha => hframe a ?_⟩
  · let i0 : Fin K.E.ntid := ⟨128 * r, by show _ < 256; omega⟩
    have hc0 : cls i0.val = 0 := by
      show cls (128 * r) = 0
      unfold cls; rw [if_pos (by omega)]
    obtain ⟨hlen, hall⟩ := (check_facts hK.check_0).2.2.2
    have hok := hall n hn
    have hmem : K.out n ∈ (K.res (cls i0.val)).writes := by
      rw [hc0]; unfold out; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hruns := w_runs hok (hK.outs n hn).2.1 (hiN i0) hc0 (hce (c0 hF) i0)
    have hdiv : i0.val / 128 = r := by show 128 * r / 128 = r; omega
    rw [hdiv] at hruns
    obtain ⟨c', i', sw', v, hsw', hw', hr', hrd, hag⟩ := hvals (c0 hF) i0 _ _ hmem hruns
    obtain ⟨hm', n', hn', rfl, hw'', ha'⟩ := at_ hsw' hr'
    have pn := width_pos (K.outs[n]).2
    have pn' := width_pos (K.outs[n']).2
    obtain ⟨rfl, hrow⟩ := apart hn hn' hr (row i') rfl ha' (by omega) (by omega)
    have hi' : i' = i0 := Fin.ext (by show i'.val = 128 * r; omega)
    have hcc : c' = c0 hF := Fin.ext (by have h1 := nctaid_size hF; have := c'.isLt; show c'.val = 0; omega)
    subst hi' hcc
    rw [w_width hok] at hrd hag
    exact ⟨v, hrd, hag⟩
  · intro c i sw b hsw hrb
    obtain ⟨-, n, hn, -, hw, hb⟩ := at_ hsw hrb
    have hi2 := row i
    have hfar := ha _ (List.getElem_mem hn)
    have pn := (hK.outs n hn).2.2.1
    rw [hw]
    have hb' : b = (K.outs[n]).1 ∨ b = (K.outs[n]).1 + (K.outs[n]).2.bytes := by
      rcases (show i.val / 128 = 0 ∨ i.val / 128 = 1 by omega) with h | h <;> rw [h] at hb <;> omega
    refine ⟨by omega, by omega, fun y cl hy hov => ?_⟩
    have h8 := hle8 y cl hy
    rw [Mem.overlaps_iff, Mem.overlaps_iff] at hov
    omega

end Kernel
end Sol.Red128
