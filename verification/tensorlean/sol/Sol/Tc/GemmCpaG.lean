import Sol.Tc.GemmAddrG

/-! # What the GEMM's copies issue

From the trace and the checker's recorded terms: a copy at place `k` of thread `i` issues one
16-byte copy from `srcN i k` to `dstN i k` (`cpa_issue`), given the valuation's agreement with the
recorded terms (`hcpaV`, the same hypothesis the trace checker takes). -/

namespace Sol.Tc.GemmAddrG
open Sol.Tc.Poly PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
  Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)
open Checks

variable [GK] [Checks]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- What a 16-byte `cp.async` that steps issues. -/
theorem exec_cpa_inv {L : Launch 𝕜} {tid : Nat} {d : Address B32} {s : Address B64} {o : Operand B32}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.cpAsync d s 16 (some o)) th sh = .next th' sh') :
    ∃ p c q z, th.addr? d = some p ∧ L.sharedCell tid false p = some c ∧ th.addr? s = some q ∧
      (th.eval o).bits? .w32 = some z ∧ sh'.inflight = sh.inflight ++ [.asyncCopy q c 16 z.toNat tid none] := by
  simp only [exec, withAddr, withSome, withCell, withInt] at h
  rcases hd : th.addr? d with _ | p <;> simp only [hd] at h
  · cases h
  rcases hc : L.sharedCell tid false p with _ | c <;> simp only [hc] at h
  · cases h
  rcases hs : th.addr? s with _ | q <;> simp only [hs] at h
  · cases h
  rcases ho : (th.eval o).bits? .w32 with _ | z <;> simp only [ho] at h
  · cases h
  refine ⟨p, c, q, z, rfl, hc, rfl, rfl, ?_⟩
  split_ifs at h
  injection h with h1 h2
  rw [← h2]

section Inv
variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}

/-- What the symbolic rule says of a `cp.async`. -/
theorem symStmtT_cpa_inv {r r₁ : SymRegs} {g : GInstr} {ws : List SymGlobalWrite} {e : Bool}
    {d : Address B32} {s : Address B64} {size : Nat} {o : Operand B32}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e)
    (hg : g.instr = .cpAsync d s size (some o)) :
    ∃ n, OccIs envV M₀ K g.site r n ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? d = some p → envV (tcVar g.site 10 0 n) = some (.int p)) ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? s = some p → envV (tcVar g.site 11 0 n) = some (.int p)) ∧
      (r.opnd o).evalVal envV M₀ = envV (tcVar g.site 12 0 n) := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ _ _ hntc => cases hS; rw [hg] at hntc; cases hntc
  | instr_cpa hgi hguard hocc hdst hsrc hsz =>
    cases hS; rw [hg] at hgi; cases hgi
    exact ⟨_, hocc, hdst, hsrc, hsz⟩
  | weaken hbase hpost _ ih => exact ih hS
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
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

theorem occIs_uniq {site : Nat} {r : SymRegs} {n m : Nat} (h₁ : OccIs envV M₀ K site r n)
    (h₂ : OccIs envV M₀ K site r m) : n = m := by
  unfold OccIs at h₁ h₂
  split at h₁
  · rename_i hK; rw [hK] at h₂; simp only at h₂; omega
  · rename_i k hK; rw [hK] at h₂; simp only at h₂; rw [h₁] at h₂; simpa using h₂
end Inv

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem size_at {gi : GInstr} (hm : gi ∈ flat body) {d : Address B32} {s : Address B64} {n : Nat}
    {ss : Option (Operand B32)} (h : gi.instr = .cpAsync d s n ss) : n = 16 ∧ ∃ o, ss = some o := by
  have := List.all_eq_true.mp sizeOK_ok gi hm
  rw [h] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  exact ⟨h1, Option.isSome_iff_exists.mp h2⟩

end Sol.Tc.GemmAddrG
