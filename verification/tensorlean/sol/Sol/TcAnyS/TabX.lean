import Sol.TcAnyS.TabT

/-! # The recorded tables, extended to `M` occurrences

`TLx M` extends the 16-trip tables of the symbolic-K run to `M` occurrences by the three-trip shift;
`iexX M` is the executor with it. Where the recorded tables answer, the extended ones answer alike, so
every step of the checked runs is a step with the extended tables; and the extended tables repeat every
three occurrences up to `M`. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG

def ldmSh (A : SymTerm) : Option SymTerm := some (rn (ρL 768) A)
def mmaSh (e : List SymTerm × List SymTerm × List SymTerm) : Option (List SymTerm × List SymTerm × List SymTerm) :=
  some (e.1.map (rn (ρL 768)), e.2.1.map (rn (ρL 768)), e.2.2.map (rn (ρL 768)))
def cpaSh (e : SymTerm × SymTerm × Int) : Option (SymTerm × SymTerm × Int) :=
  (shiftS e.2.1).map fun S' => (rn (ρL 768) e.1, S', e.2.2)

/-- The sites with an entry past occurrence 0. -/
def loopSites {β : Type} (l : List ((Nat × Nat) × β)) : List Nat := (l.filter fun e => 1 ≤ e.1.2).map (·.1.1)

theorem mem_loopSites {β : Type} {l : List ((Nat × Nat) × β)} {s n : Nat} {v : β} (h : l.lookup (s, n) = some v)
    (hn : 1 ≤ n) : s ∈ loopSites l := by
  have hm := lookup_mem' h
  simp only [loopSites, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨((s, n), v), ⟨hm, hn⟩, rfl⟩

/-- The tables extended to `M` occurrences. -/
def TLx (M : Nat) : TcCfg :=
  { K := TL.K, ldm := genTab TL.ldm ldmSh 16 (loopSites TL.ldm) M,
    mma := genTab TL.mma mmaSh 16 (loopSites TL.mma) M,
    cpa := genTab TL.cpa cpaSh 14 (loopSites TL.cpa) M, ldv := TL.ldv, stw := TL.stw }

/-- The executor with the extended tables. -/
def iexX (M : Nat) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL (TLx M) Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps rmG (decS 16) pr (.instr gi)

set_option maxRecDepth 100000 in
theorem ldm_keys : ∀ e ∈ TL.ldm, e.1.2 < 16 := by
  have : TL.ldm.all (fun e => decide (e.1.2 < 16)) = true := by decide
  intro e he; simpa using List.all_eq_true.mp this e he
set_option maxRecDepth 100000 in
theorem mma_keys : ∀ e ∈ TL.mma, e.1.2 < 16 := by
  have : TL.mma.all (fun e => decide (e.1.2 < 16)) = true := by decide
  intro e he; simpa using List.all_eq_true.mp this e he
set_option maxRecDepth 100000 in
theorem cpa_keys : ∀ e ∈ TL.cpa, e.1.2 < 14 := by
  have : TL.cpa.all (fun e => decide (e.1.2 < 14)) = true := by decide
  intro e he; simpa using List.all_eq_true.mp this e he

theorem ldmX_per {M s n : Nat} {A : SymTerm} (h1 : 1 ≤ n) (h2 : n + 3 < M)
    (h : (TLx M).ldm.lookup (s, n) = some A) : (TLx M).ldm.lookup (s, n + 3) = some (rn (ρL 768) A) :=
  genTab_per (by norm_num) ldm_keys (fun s n v hv hn => mem_loopSites hv hn)
    (fun s n v hn h3 hv => ldm_per hn h3 hv) h1 h2 h

theorem mmaX_per {M s n : Nat} {As Bs Cs : List SymTerm} (h1 : 1 ≤ n) (h2 : n + 3 < M)
    (h : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) :
    (TLx M).mma.lookup (s, n + 3) = some (As.map (rn (ρL 768)), Bs.map (rn (ρL 768)), Cs.map (rn (ρL 768))) :=
  genTab_per (sh := mmaSh) (by norm_num) mma_keys (fun s n v hv hn => mem_loopSites hv hn)
    (fun s n v hn h3 hv => by obtain ⟨A, B, C⟩ := v; exact mma_per hn h3 hv) h1 h2 h

theorem cpaX_per {M s n : Nat} {D S : SymTerm} {z : Int} (h1 : 1 ≤ n) (h2 : n + 3 < M)
    (h : (TLx M).cpa.lookup (s, n) = some (D, S, z)) :
    (TLx M).cpa.lookup (s, n + 3) = cpaSh (D, S, z) :=
  genTab_per (sh := cpaSh) (by norm_num) cpa_keys (fun s n v hv hn => mem_loopSites hv hn)
    (fun s n v hn h3 hv => by
      obtain ⟨D, S, z⟩ := v
      obtain ⟨S', hS, hl⟩ := cpa_per hn h3 hv
      rw [hl]; simp [cpaSh, hS]) h1 h2 h


theorem tcCase_mono {T T' : TcCfg} (hK : T'.K = T.K)
    (hl : ∀ k v, T.ldm.lookup k = some v → T'.ldm.lookup k = some v)
    (hm : ∀ k v, T.mma.lookup k = some v → T'.mma.lookup k = some v)
    (hc : ∀ k v, T.cpa.lookup k = some v → T'.cpa.lookup k = some v)
    {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCase T defV pr gi = some r) : tcCase T' defV pr gi = some r := by
  unfold tcCase at h ⊢
  rw [hK]
  split at h
  · rename_i ds a hg hi
    cases hn : occOf T.K pr gi.site with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      cases hA : T.ldm.lookup (gi.site, n) with
      | none => rw [hA] at h; cases h
      | some A => rw [hA] at h; rw [hl _ _ hA]; exact h
  · rename_i d a b c hg hi
    cases hn : occOf T.K pr gi.site with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      cases hA : T.mma.lookup (gi.site, n) with
      | none => rw [hA] at h; cases h
      | some A => rw [hA] at h; rw [hm _ _ hA]; exact h
  · rename_i dA sA o hg hi
    cases hn : occOf T.K pr gi.site with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      cases hA : T.cpa.lookup (gi.site, n) with
      | none => rw [hA] at h; cases h
      | some A => rw [hA] at h; rw [hc _ _ hA]; exact h
  · cases h

theorem shvCase_congr {T T' : TcCfg} (h1 : T'.ldv = T.ldv) (h2 : T'.stw = T.stw) (defV : Var → Bool)
    (pr : PureRegs) (gi : GInstr) : shvCase T' defV pr gi = shvCase T defV pr gi := by
  unfold shvCase; rw [h1, h2]

set_option maxRecDepth 100000 in
theorem iex_le_iexX (M : Nat) {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (h : iex pr gi = some r) :
    iexX M pr gi = some r := by
  unfold iex at h; unfold iexX
  simp only [pathExecT] at h ⊢
  split_ifs at h ⊢
  · exact h
  · rw [shvCase_congr (T := TL) (T' := TLx M) rfl rfl]; exact h
  · exact tcCase_mono (T := TL) (T' := TLx M) rfl (fun k v hv => lookup_genTab_lo (N := 16) (M := M) hv)
        (fun k v hv => lookup_genTab_lo (N := 16) (M := M) hv) (fun k v hv => lookup_genTab_lo (N := 14) (M := M) hv) h
  · exact h


theorem ctstep_mono {B : Stmt} {i₁ i₂ : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    (hi : ∀ pr gi r, i₁ pr gi = some r → i₂ pr gi = some r) {c : CSt} {x : CSt × PureExecResult}
    (h : ctstep B i₁ dec c = some x) : ctstep B i₂ dec c = some x := by
  have hc : ∀ gi k, ctinstr i₁ c gi k = some x → ctinstr i₂ c gi k = some x := by
    intro gi k h'
    unfold ctinstr at h' ⊢
    cases hr : i₁ c.regs gi with
    | none => rw [hr] at h'; cases h'
    | some r => rw [hr] at h'; rw [hi _ _ _ hr]; exact h'
  unfold ctstep at h ⊢
  split at h
  · cases h
  · rename_i hex
    rw [if_neg hex]
    split at h
    · cases h
    · split at h
      all_goals first
        | exact h
        | (split at h
           · cases h
           · exact hc _ _ h)

theorem cstepN_mono {B : Stmt} {i₁ i₂ : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
    (hi : ∀ pr gi r, i₁ pr gi = some r → i₂ pr gi = some r) :
    ∀ {n : Nat} {a b : CSt}, cstepN B i₁ dec n a = some b → cstepN B i₂ dec n a = some b
  | 0, a, b, h => h
  | n + 1, a, b, h => by
    simp only [cstepN] at h ⊢
    cases hs : ctstep B i₁ dec a with
    | none => rw [hs] at h; cases h
    | some x =>
      rw [hs] at h
      rw [ctstep_mono hi hs]
      exact cstepN_mono hi h

end Sol.TcAnyS
