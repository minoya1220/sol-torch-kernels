import Sol.TcAnyM.StvChk10
import Sol.TcAnyM.StvChk11

/-! # The output stores' ranges for `T` tiles: from the drains to the run -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival)

theorem walkDM_iexL {s : List (Nat × SymTerm × SymTerm)} {T0 n : Nat} {a b : CSt} (hw : walkDM s T0 n a b = true) :
    cstepN Sol.Tc.Gemm.body (iexL s) (decS T0) n a = some b := by
  obtain ⟨c, h1, h2⟩ := walkDM_at (M := 0) hw n le_rfl
  rw [cstepN_det h2 (walkDM_sound (M := 0) hw).1] at h1
  exact h1

theorem ck9_at : recD 9 1900 = some (ckD9.getD 19 s4134) := by
  have h := walkDM_append d9_00 (walkDM_append d9_01 (walkDM_append d9_02 (walkDM_append d9_03 (walkDM_append d9_04 (walkDM_append d9_05 (walkDM_append d9_06 (walkDM_append d9_07 (walkDM_append d9_08 (walkDM_append d9_09 (walkDM_append d9_10 (walkDM_append d9_11 (walkDM_append d9_12 (walkDM_append d9_13 (walkDM_append d9_14 (walkDM_append d9_15 (walkDM_append d9_16 (walkDM_append d9_17 (d9_18))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100)))))))))))))))))) = 1900 from rfl, ckD9_head] at h
  exact walkDM_iexL h

theorem ck10_at : recD 10 2500 = some (ckD10.getD 25 s4134) := by
  have h := walkDM_append d10_00 (walkDM_append d10_01 (walkDM_append d10_02 (walkDM_append d10_03 (walkDM_append d10_04 (walkDM_append d10_05 (walkDM_append d10_06 (walkDM_append d10_07 (walkDM_append d10_08 (walkDM_append d10_09 (walkDM_append d10_10 (walkDM_append d10_11 (walkDM_append d10_12 (walkDM_append d10_13 (walkDM_append d10_14 (walkDM_append d10_15 (walkDM_append d10_16 (walkDM_append d10_17 (walkDM_append d10_18 (walkDM_append d10_19 (walkDM_append d10_20 (walkDM_append d10_21 (walkDM_append d10_22 (walkDM_append d10_23 (d10_24))))))))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100)))))))))))))))))))))))) = 2500 from rfl, ckD10_head] at h
  exact walkDM_iexL h

theorem ck11_at : recD 11 3100 = some (ckD11.getD 31 s4134) := by
  have h := walkDM_append d11_00 (walkDM_append d11_01 (walkDM_append d11_02 (walkDM_append d11_03 (walkDM_append d11_04 (walkDM_append d11_05 (walkDM_append d11_06 (walkDM_append d11_07 (walkDM_append d11_08 (walkDM_append d11_09 (walkDM_append d11_10 (walkDM_append d11_11 (walkDM_append d11_12 (walkDM_append d11_13 (walkDM_append d11_14 (walkDM_append d11_15 (walkDM_append d11_16 (walkDM_append d11_17 (walkDM_append d11_18 (walkDM_append d11_19 (walkDM_append d11_20 (walkDM_append d11_21 (walkDM_append d11_22 (walkDM_append d11_23 (walkDM_append d11_24 (walkDM_append d11_25 (walkDM_append d11_26 (walkDM_append d11_27 (walkDM_append d11_28 (walkDM_append d11_29 (d11_30))))))))))))))))))))))))))))))
  rw [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100)))))))))))))))))))))))))))))) = 3100 from rfl, ckD11_head] at h
  exact walkDM_iexL h

/-- The drain's states from its last checked stretch on pass the store check. -/
theorem recD_stv {T0 j : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hj : j < nOf T0)
    (hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j)) {c : CSt}
    (hc : recD T0 j = some c) : stvAddrOK c = true := by
  rcases hT0 with rfl | rfl | rfl
  · have := hj0.1 rfl
    unfold recD at hc
    rw [show j = 1900 + (j - 1900) by omega, cstepN_add] at hc
    have hk := ck9_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    exact walkSV_sound sv9 (j - 1900) (by simp [nOf] at hj; omega) c hc
  · have := hj0.2.1 rfl
    unfold recD at hc
    rw [show j = 2500 + (j - 2500) by omega, cstepN_add] at hc
    have hk := ck10_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    exact walkSV_sound sv10 (j - 2500) (by simp [nOf] at hj; omega) c hc
  · have := hj0.2.2 rfl
    unfold recD at hc
    rw [show j = 3100 + (j - 3100) by omega, cstepN_add] at hc
    have hk := ck11_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    exact walkSV_sound sv11 (j - 3100) (by simp [nOf] at hj; omega) c hc

def noStvgPT : Bool := (List.range 846).all (fun k => preTab.lookup k != some .stvg) &&
  (List.range 578).all (fun k => tripTab.lookup k != some .stvg)

theorem noStvgPT_ok : noStvgPT = true := by decide +kernel

def tailStvg : Bool := tailTab.all fun e => e.2 != .stvg || e.1 == 1409 || e.1 == 1432 || e.1 == 1455 || e.1 == 1475

theorem tailStvg_ok : tailStvg = true := by decide +kernel

theorem stvg_place {T k : Nat} (h : kdF T k = some .stvg) :
    barLast T < k ∧ (k - barLast T = 1409 ∨ k - barLast T = 1432 ∨ k - barLast T = 1455 ∨ k - barLast T = 1475) := by
  have hn := noStvgPT_ok
  simp only [noStvgPT, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hn
  unfold kdF at h
  split_ifs at h with h1 h2
  · exact absurd h (hn.1 k h1)
  · exact absurd h (hn.2 _ (Nat.mod_lt _ (by omega)))
  · refine ⟨by omega, ?_⟩
    have hm := lookup_memQ h
    have := List.all_eq_true.mp tailStvg_ok _ hm
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    omega

theorem cdecode_head {c : CSt} {s : TSt} (hd : cdecode Sol.Tc.Gemm.body c = some s) {gi : GInstr} {rest : List Stmt}
    (hc : s.cont = .instr gi :: rest) :
    ∃ f k, c.fr = f :: k ∧ f.dec Sol.Tc.Gemm.body = some (.instr gi) ∧ s.regs = c.regs := by
  obtain ⟨fr, regs, ex⟩ := c
  unfold cdecode at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp only at hc
  subst hc
  cases fr with
  | nil => simp at hl
  | cons f k =>
    simp only [List.mapM_cons, bind, Option.bind] at hl
    rcases hf : f.dec Sol.Tc.Gemm.body with _ | x <;> rw [hf] at hl
    · cases hl
    simp only at hl
    rcases hk : k.mapM (Frame.dec Sol.Tc.Gemm.body) with _ | y <;> rw [hk] at hl
    · cases hl
    simp only [pure, Option.some.injEq, List.cons.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    exact ⟨f, k, rfl, hf, rfl⟩

theorem stv_addr_eq {m : Nat} {a b : PureRegs} {gi : GInstr} (hok : stvOKM a gi = true) (h : TripRel m a b)
    {t : ITy} {w : Width} {x : Address (.bits .w64)} {vs : List (Operand (.bits w))}
    (hi : gi.instr = .stv .global t w x vs) : b.addr x = a.addr x := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  simp only [stvOKM, Bool.and_eq_true, Option.isNone_iff_eq_none, symTermEq_eq_beq, beq_iff_eq] at hok
  obtain ⟨⟨hg, hbase⟩, hok⟩ := hok
  have hbase' := Sol.TcAnyM.rn_fix_any hbase (768 * m)
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase', h.1]
  rw [hi] at hok
  simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hs, hA, -⟩ := hok
  rw [← addr_agree hbs x (agree_rnR h (srcsPlainM_of hs)), addr_rn hL.inj hL.initReg,
    Sol.TcAnyM.rn_fix_any hA _]

set_option maxRecDepth 4000 in
/-- At a global store of the `T`-tile run, the address reads as a polynomial below `2^60` in every lane,
and the stored range is at most 64 bytes. -/
theorem stvg_addrT {M T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest)
    {t : ITy} {w : Width} {x : Address (.bits .w64)} {vs : List (Operand (.bits w))}
    (hi : gi.instr = .stv .global t w x vs) :
    vs.length * t.width.bytes ≤ 64 ∧ ∀ i < 128, ∃ p, pev (CT i) (s.regs.addr x) = some p ∧
      0 ≤ (ival Bd p).1 ∧ (ival Bd p).2 + 64 < 2 ^ 60 := by
  obtain ⟨hk, -, hkdF⟩ := Sol.TcAnyM.ThreadM.head_info_T hM hT0 hm hT h4 hs hc
  have hkd : kdF T k = some .stvg := (hkdF .stvg).mpr ⟨by rw [hi]; rfl, by rw [hi]; rfl⟩
  obtain ⟨hlt, hd⟩ := stvg_place hkd
  have hbar : barLast T = barLast T0 + 1734 * m := by
    show 1221 + 578 * (T - 3) = 1221 + 578 * (T0 - 3) + 1734 * m
    rcases hT0 with rfl | rfl | rfl <;> omega
  have hb0 : 4134 ≤ barLast T0 := by rcases hT0 with rfl | rfl | rfl <;> simp [barLast]
  have hj : k = 4134 + 1734 * m + (barLast T0 + (k - barLast T) - 4134) := by omega
  set j := barLast T0 + (k - barLast T) - 4134 with hjdef
  have hjv : j = barLast T0 + (k - barLast T) - 4134 := hjdef
  have hjn : j < nOf T0 := by
    rcases hT0 with rfl | rfl | rfl <;> simp only [nOf] <;>
      (rcases hd with h | h | h | h <;> rw [h] at hjv <;> simp only [barLast] at hjv <;> omega)
  have hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
      (rcases hd with h | h | h | h <;> rw [h] at hjv <;> simp only [barLast] at hjv <;> omega)
  obtain ⟨c, c', hc1, hc2, hrel⟩ := place_drain hM hT0 hm hT h4 hjn.le
  have hs' := hs
  rw [gemmST_eq, hj, hc2, Option.bind_some] at hs'
  obtain ⟨f, kk, hfr, hfd, hreg⟩ := cdecode_head hs' hc
  have hfr' : c.fr = f :: kk := hrel.1.trans hfr
  -- the store check at the drain's state
  have hsv := recD_stv hT0 hjn hj0 hc1
  simp only [stvAddrOK, hfr', hfd, hi, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hsv
  obtain ⟨hlen, hall⟩ := hsv
  -- the drain step's check gives the address's equality
  obtain ⟨c0, h01, h02⟩ := walkDM_at (M := M) (drainW_of hT0) j hjn.le
  have hc0 : c0 = c := by unfold recD at hc1; rw [h01] at hc1; injection hc1
  subst hc0
  have hstep := (walkDM_sound (M := M) (drainW_of hT0)).2 j hjn c0 h02
  have hW' : instrDM (stwOf T0) c0.regs gi = true := by
    simp only [stepDM, Bool.and_eq_true, hfr'] at hstep
    simpa [hfd] using hstep.2
  have hok := instrDM_gst hW' (by simp [notGSt, hi])
  have heq := stv_addr_eq hok hrel.2.2 hi
  rw [hreg, heq]
  refine ⟨hlen, fun i hi' => ?_⟩
  have := hall i hi'
  rcases hp : pev (CT i) (c0.regs.addr x) with _ | p <;> rw [hp] at this
  · cases this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨p, rfl, this⟩

end Sol.TcAnyM
