import Sol.TcAnyS.KS
import Sol.TcAny.RenameExec
import Sol.Tc.PathExecT

/-! # Tensor-core instructions under the trip shift

Moving a tensor-core result from occurrence `n` to `n + k` is the loop renaming by `256 k` places.
So with the occurrence register `k` larger, the tables `k` occurrences on equal to the renamed ones,
and the operands renamed, the `ldmatrix` and `mma.sync` cases give the renamed result. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc

theorem tcVar_ρL (k site role j n : Nat) (hs : 399 ≤ site) (hr : 4 ≤ role) (hr' : role < 16) :
    ρL (256 * k) (tcVar site role j n) = tcVar site role j (n + k) := by
  have hm : movedW site (role + 16 * j + 256 * n) := ⟨hs, by omega⟩
  simp only [tcVar, ρL, hm, if_true, Var.warpValue.injEq, and_true, true_and]
  ring

theorem setTcP_ρL (k : Nat) (pr : PureRegs) (site role n : Nat) (ds : List (Reg B32))
    (hs : 399 ≤ site) (hr : 4 ≤ role) (hr' : role < 16) :
    rnR (ρL (256 * k)) (setTcP pr site role n ds) = setTcP (rnR (ρL (256 * k)) pr) site role (n + k) ds := by
  unfold setTcP
  rw [foldl_set_rn]
  · congr 1
    funext p x
    simp [tcVar_ρL k site role x.2 n hs hr hr']

theorem regsEq_rn {ρ : Var → Var} (hρ : Function.Injective ρ) {pr pr' : PureRegs} {rs : List (Reg B32)}
    (h : ∀ r ∈ rs, pr'.get B32 r.idx = rn ρ (pr.get B32 r.idx)) (ts : List SymTerm) :
    regsEq pr' rs (ts.map (rn ρ)) = regsEq pr rs ts := by
  unfold regsEq
  rw [List.length_map]
  congr 1
  induction rs generalizing ts with
  | nil => simp
  | cons r rs ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons]
      rw [h r (by simp), symTermEq_eq_beq, symTermEq_eq_beq, beq_rn hρ,
        ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) ts]

/-- The `ldmatrix` and `mma.sync` cases with the occurrence `k` on: where the tables `k` occurrences
on hold the renamed entries and the instruction's operands are renamed, a result on `pr` gives one on
`pr'` whose registers are the same tensor-core results, `k` occurrences on. -/
theorem tcCase_shift (k : Nat) {T : TcCfg} {defV : Var → Bool}
    (hdV : ∀ v, defV (ρL (256 * k) v) = defV v) {pr pr' : PureRegs} {gi : GInstr} (hs : 399 ≤ gi.site)
    (n₀ : Nat) (hocc₀ : occOf T.K pr gi.site = some n₀) (hocc : occOf T.K pr' gi.site = some (n₀ + k))
    (hldm : ∀ A, T.ldm.lookup (gi.site, n₀) = some A → T.ldm.lookup (gi.site, n₀ + k) = some (rn (ρL (256 * k)) A))
    (hmma : ∀ As Bs Cs, T.mma.lookup (gi.site, n₀) = some (As, Bs, Cs) →
      T.mma.lookup (gi.site, n₀ + k) = some (As.map (rn (ρL (256 * k))), Bs.map (rn (ρL (256 * k))), Cs.map (rn (ρL (256 * k)))))
    (haddr : ∀ {τ : Ty} (a : Address τ), a.regs ⊆ gi.instr.srcs → pr'.addr a = rn (ρL (256 * k)) (pr.addr a))
    (hget : ∀ r : Reg B32, (B32, r.idx) ∈ gi.instr.srcs → pr'.get B32 r.idx = rn (ρL (256 * k)) (pr.get B32 r.idx))
    (hk : ∀ dA sA x o, gi.instr ≠ .cpAsync dA sA x o) {r : PureExecResult} (h : tcCase T defV pr gi = some r) :
    ∃ site role n ds, 4 ≤ role ∧ role < 16 ∧ site = gi.site ∧ (∀ d ∈ ds, (B32, d.idx) ∈ gi.instr.dsts) ∧
      r = ⟨setTcP pr site role n ds, [], [], [], [], false⟩ ∧
      tcCase T defV pr' gi = some ⟨setTcP pr' site role (n + k) ds, [], [], [], [], false⟩ := by
  have hL := ρL_loopRn (d := 256 * k) (by omega)
  unfold tcCase at h ⊢
  split at h
  · rename_i sh ds a hg hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, A, hA, h⟩ := h
    rw [hocc₀, Option.some.injEq] at hn; subst hn
    have hsrc : a.regs ⊆ gi.instr.srcs := by rw [hi]; simp [Instr.srcs]
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨gi.site, 4, n₀, ds, by omega, by omega, rfl, by intro d hd; rw [hi]; simp [Instr.dsts]; exact ⟨d, hd, rfl⟩, rfl, ?_⟩
    simp only [hg, hi, Option.bind_eq_bind, hocc, Option.bind_some, hldm A hA, haddr a hsrc,
      isTotalInt_rn hdV, symTermEq_eq_beq, beq_rn hL.inj]
    simp only [symTermEq_eq_beq] at hc
    simp [hc]
  · rename_i s1 s2 d a b c s3 hg hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, ⟨As, Bs, Cs⟩, hA, h⟩ := h
    rw [hocc₀, Option.some.injEq] at hn; subst hn
    have hin : ∀ rs : List (Reg B32), (∀ r ∈ rs, (B32, r.idx) ∈ gi.instr.srcs) →
        ∀ r ∈ rs, pr'.get B32 r.idx = rn (ρL (256 * k)) (pr.get B32 r.idx) :=
      fun rs hrs r hr => hget r (hrs r hr)
    have hsr : ∀ r ∈ a ++ b ++ c, (B32, r.idx) ∈ gi.instr.srcs := by
      intro r hr; rw [hi]; simp only [Instr.srcs, List.mem_map]; exact ⟨r, hr, rfl⟩
    have ga := hin a (fun r hr => hsr r (by simp [hr]))
    have gb := hin b (fun r hr => hsr r (by simp [hr]))
    have gc := hin c (fun r hr => hsr r (by simp [hr]))
    simp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨gi.site, 6, n₀, d, by omega, by omega, rfl, by intro x hx; rw [hi]; simp [Instr.dsts]; exact ⟨x, hx, rfl⟩, rfl, ?_⟩
    simp only [hi, Option.bind_eq_bind, hocc, Option.bind_some, hmma As Bs Cs hA,
      regsEq_rn hL.inj ga, regsEq_rn hL.inj gb, regsEq_rn hL.inj gc, hc, if_true]
  · rename_i dA sA x o hg hi
    exact absurd hi (hk dA sA x o)
  · simp at h

end Sol.TcAnyS
