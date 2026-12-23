import Reconstruct.PureCert
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.StmtCert
/-! A loop rule for TensorLean's value-level judgment `SymStmt`.

`SymStmt` already has one constructor per loop iteration (`doWhile_step`) and one for the last
(`doWhile_base`), so a loop can be followed only by unfolding it by hand, once per iteration, with
the trip count known. `doWhile_iter` closes the loop in one step for any trip count `N ≥ 1`: given a
family of symbolic register states `r k`, one per iteration boundary, where each run of the body
takes `r k` to `r (k + 1)` without exiting, and the loop guard evaluates to 1 after every iteration
but the last and to 0 after the last, the whole loop takes `r 0` to `r N`, with the body's writes
in order.

`doWhile_pure` states the same with each iteration's body run checked by TensorLean's shipped
kernel-reducible executor (`pureExecStmt`, through `pureExecStmt_sound`), so a body that the
executor runs needs no hand proof per iteration. -/
namespace Sol.LoopRule

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The writes of iterations `k, k + 1, …, N - 1`, in order. -/
def iterWrites (ws : ℕ → List SymGlobalWrite) (k N : ℕ) : List SymGlobalWrite :=
  ((List.range (N - k)).map fun j => ws (k + j)).flatten

theorem iterWrites_last (ws : ℕ → List SymGlobalWrite) (k : ℕ) :
    iterWrites ws k (k + 1) = ws k := by
  simp [iterWrites]

theorem iterWrites_cons (ws : ℕ → List SymGlobalWrite) {k N : ℕ} (h : k + 1 < N) :
    iterWrites ws k N = ws k ++ iterWrites ws (k + 1) N := by
  unfold iterWrites
  obtain ⟨m, hm⟩ : ∃ m, N - k = m + 1 := ⟨N - k - 1, by omega⟩
  have hm' : N - (k + 1) = m := by omega
  rw [hm, hm', List.range_succ_eq_map]
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- **Loop rule.** -/
theorem doWhile_iter {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {b : Stmt} {c : Guard} {N : ℕ} (hN : 0 < N)
    (r : ℕ → SymRegs) (ws : ℕ → List SymGlobalWrite)
    (hbody : ∀ k < N, SymStmt L tid envV M₀ R_env (r k) b (r (k + 1)) (ws k) false)
    (htrue : ∀ k, k + 1 < N → ((r (k + 1)).guard c).evalVal envV M₀ = some (.int 1))
    (hfalse : ((r N).guard c).evalVal envV M₀ = some (.int 0)) :
    SymStmt L tid envV M₀ R_env (r 0) (.doWhile b c) (r N) (iterWrites ws 0 N) false := by
  -- induction on the number of iterations left
  suffices h : ∀ m k, k + m + 1 = N →
      SymStmt L tid envV M₀ R_env (r k) (.doWhile b c) (r N) (iterWrites ws k N) false by
    exact h (N - 1) 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk
    have hkN : k + 1 = N := by omega
    subst hkN
    rw [iterWrites_last]
    exact .doWhile_base hfalse (hbody k (by omega))
  | succ m ih =>
    intro k hk
    have hlt : k + 1 < N := by omega
    rw [iterWrites_cons ws hlt]
    exact .doWhile_step (htrue k hlt) (hbody k (by omega)) (ih (k + 1) (by omega))

/-- **Loop rule with the body run by the shipped executor.** Each iteration's body is checked by
`pureExecStmt` from that iteration's registers `pr k`: it returns `pr (k + 1)` with no writes and no
exit, and the side conditions of `pureExecStmt_sound` hold for its reads and guards. -/
theorem doWhile_pure {block : Dim3} {E : PtxSem.Symbolic.Reconstruct.Summary.KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜}
    {M₀ : Mem 𝕜} (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (cta : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {b : Stmt} {c : Guard} {N : ℕ} (hN : 0 < N)
    (pr : ℕ → PureRegs) (res : ℕ → PureExecResult)
    (hexec : ∀ k < N, pureExecStmt block ps (pr k) b = some (res k))
    (hregs : ∀ k < N, (res k).regs = pr (k + 1))
    (hnoexit : ∀ k < N, (res k).mayExit = false)
    (hfit : ∀ k < N, ∀ a_r w_r,
      readsFootprint (gridEnvV L E.ntid cta i_th) M₀ (res k).reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ k < N, ∀ bs ∈ (res k).stvBases, ∀ p : Nat,
      bs.addr.evalVal (gridEnvV L E.ntid cta i_th) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < bs.len, p + j * bs.width.bytes < 2 ^ 64)
    (hite : ∀ k < N, ∀ g ∈ (res k).iteGuards,
      ∃ bb : Bool, g.evalVal (gridEnvV L E.ntid cta i_th) M₀ = some (.int (if bb then 1 else 0)))
    (R_env : Nat → Width → Prop)
    (hR : ∀ k < N, ∀ a w, readsFootprint (gridEnvV L E.ntid cta i_th) M₀ (res k).reads a w → R_env a w)
    (htrue : ∀ k, k + 1 < N →
      ((pr (k + 1)).toSymRegs.guard c).evalVal (gridEnvV L E.ntid cta i_th) M₀ = some (.int 1))
    (hfalse : ((pr N).toSymRegs.guard c).evalVal (gridEnvV L E.ntid cta i_th) M₀ = some (.int 0)) :
    SymStmt (L.cta cta.val) i_th.val (gridEnvV L E.ntid cta i_th) M₀ R_env
      (pr 0).toSymRegs (.doWhile b c) (pr N).toSymRegs
      (iterWrites (fun k => (res k).writes) 0 N) false := by
  refine doWhile_iter hN (fun k => (pr k).toSymRegs) (fun k => (res k).writes) ?_ htrue hfalse
  intro k hk
  have h := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize cta i_th (hexec k hk)
    (hfit k hk) (hstv k hk) (hite k hk)
  rw [hregs k hk, hnoexit k hk] at h
  exact symStmt_mono_reads (hR k hk) h

end Sol.LoopRule
