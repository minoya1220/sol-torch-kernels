import Sol.Tc.GemmOutValE
import Sol.Tc.GemmCoverE

/-! # The GEMM's function on any `M × N` (`N` a multiple of 8)

Each output write that runs stores, at C's cell of row `64 cx + r < M`, columns `64 cy + cc`,
`64 cy + cc + 1 < N`, the bf16 of those two elements' exact sums (`out_val`); every such cell is
written (`cover`); with the grid theorem, the final memory holds those values (`gemm_correctE_all`). -/

namespace Sol.Tc.GemmOutE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.GemmFragE Sol.Tc.GemmGridE
open Sol.Tc.GemmOutG (cellOK valVars valVars_eq pack_num split_eq)
open Sol.Tc.GemmAddrE (szN srcN)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Poly (Poly pev eval InB sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

theorem outPartE_all (a : Nat) (ha : a < 8) : outPartE a = true := by
  exact outPart_ok a ha

theorem wOK_at {t : Nat} (ht : t < 128) {b : Nat} (hb : b < 4) {w : SymGlobalWrite} (hw : w ∈ wb.getD b []) :
    wOK t b w = true := by
  have h := List.all_eq_true.mp (outPartE_all (t / 16) (by omega)) t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_range.mpr hb)) w hw

/-- What the grid checks say of a write of block `b`. -/
theorem wr_cert {t : Nat} (ht : t < 128) {b : Nat} (hb : b < 4) {w : SymGlobalWrite} (hw : w ∈ wb.getD b []) :
    w.width = .w32 ∧ w.guard = .const 1 ∧ ∃ p X1 Y1 X2 Y2, pev (CT t) w.addr = some p ∧
      gCmp t (gsE.getD b .unknown) = some ((X1, Y1), (X2, Y2)) ∧ certC p X1 Y1 X2 Y2 = true := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (thOK_at ht).1 b (List.mem_range.mpr hb)) w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hw32, hg⟩, h2⟩ := hc
  refine ⟨hw32, ?_, ?_⟩
  · split at hg
    · assumption
    · cases hg
  · split at h2
    · rename_i p X1 Y1 X2 Y2 hp hg'
      exact ⟨p, X1, Y1, X2, Y2, hp, hg', h2⟩
    · cases h2

theorem certC_Y {p X1 Y1 X2 Y2 : Poly} (h : certC p X1 Y1 X2 Y2 = true) : Y1 = nP ∧ Y2 = mP := by
  unfold certC at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩

/-! ## Where each choice records its writes -/

theorem wrAtT_writes {m j : Nat} {l : List SymGlobalWrite} (h : wrAtT m j = some l) :
    writesAt iex (decV m) (gemmSV m) (kE + j) = l := by
  unfold wrAtT at h
  unfold writesAt
  rw [Sol.Tc.GemmFootE.gemmSV_tail]
  rcases hs : (cstepN Sol.Tc.Gemm.body iex (decV m) j cEndLE).bind (cdecode Sol.Tc.Gemm.body) with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only [Option.bind_some] at h ⊢
  rcases ht : tstep iex (decV m) s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact h

/-- A choice that takes branch `b` records each of block `b`'s writes. -/
theorem of_wb {m : Nat} (hm : m < 16) {b : Nat} (hb : b < 4) (hbv : (bv m).getD b true = false)
    {w : SymGlobalWrite} (hw : w ∈ wb.getD b []) : ∃ k, w ∈ writesAt iex (decV m) (gemmSV m) k := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp posOKE_ok m (List.mem_range.mpr hm)) b
    (List.mem_range.mpr hb)
  rw [hbv, Bool.false_or] at hok
  rcases hl : wrAtT m (posT m b) with _ | l
  · rw [hl] at hok; cases hok
  rw [hl] at hok
  simp only [wsEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
  have hq' : q < l.length := by omega
  have := hall (l[q], (wb.getD b [])[q]) (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  refine ⟨kE + posT m b, ?_⟩
  have he := wEq_eq this
  simp only at he
  rw [wrAtT_writes hl, ← he]
  exact List.getElem_mem hq'

/-! ## Addresses and values at the launch -/

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {L : Launch 𝕜} {M₀ : Mem 𝕜} {M N pA pB pC : Nat}
open Sol.Tc.GemmLaunchE Sol.Tc.GemmInstrE PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

omit [Spec.Transcendental 𝕜] in
/-- C's cell of CTA `c` at tile row `r`, column `cc`: batch `cz`, row `64 cx + r`, column `64 cy + cc`. -/
abbrev cAddrE (L : Launch 𝕜) (M N pC : Nat) (c : Fin L.nctaid.size) (r cc : Nat) : Nat :=
  pC + 2 * (M * N * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).x + r) * N + (64 * (L.nctaid.pos c.val).y + cc))

/-- C's element at batch `b`, row `R`, column `Cc`: row `R` of batch `b` of A against row `Cc` of
batch `b` of B over the (64 * nT) columns, exactly. A is row-major `M × (64 * nT)` per batch at `pA`, B row-major
`N × (64 * nT)` per batch at `pB`. -/
def CvalE (M₀ : Mem 𝕜) (M N pA pB b R Cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => bfR M₀ (pA + 2 * ((64 * nT) * (M * b + R) + k)) *
    bfR M₀ (pB + 2 * ((64 * nT) * (N * b + Cc) + k))).sum

variable (hF : LaunchE L M N pA pB pC)
include hF

theorem outPE_eval (c : Fin L.nctaid.size) (r cc : Nat) :
    eval (aOf L c) (outPE r cc) = (cAddrE L M N pC c r cc : ℤ) := by
  have h6 := eval_a6 hF c
  have hn := eval_nP hF c
  have hm := eval_mP hF c
  simp only [outPE, cAddrE, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul,
    Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, hn, hm] at h6 ⊢
  simp only [aOf] at h6 ⊢
  push_cast
  linear_combination h6

omit hF in
theorem eval_of_sub_nil {a : Nat → Int} {p q : Poly} (h : sub p q = []) : eval a p = eval a q := by
  have := congrArg (eval a) h
  rw [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_nil] at this
  omega

/-- What `wOK` gives at the launch, for thread `i`'s write `w` of block `b`. -/
theorem wOK_eval (c : Fin L.nctaid.size) (i : Fin 128) {b : Nat} (hb : b < 4) {w : SymGlobalWrite}
    (hw : w ∈ wb.getD b []) :
    ∃ r cc : Nat, r < 64 ∧ cc < 64 ∧ cc % 2 = 0 ∧
      w.addr.evalVal (envV L M₀ c i) M₀ = some (.int (cAddrE L M N pC c r cc)) ∧
      (∃ p, pev (CT i.val) w.addr = some p ∧ decE p = (r, cc)) ∧
      (gB (aOf L c) i.val (gsE.getD b .unknown) = false ↔
        64 * (L.nctaid.pos c.val).x + r < M ∧ 64 * (L.nctaid.pos c.val).y + cc / 8 * 8 < N) ∧
      ∃ s1 m1 s2 m2, valVars w.val = some ((s1, m1), (s2, m2)) ∧ cellOK i.val s1 m1 r cc = true ∧
        cellOK i.val s2 m2 r (cc + 1) = true ∧
        (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6) := by
  have hA := inB_ok hF c
  have hok := wOK_at i.isLt hb hw
  unfold wOK at hok
  split at hok
  · rename_i s1 m1 s2 m2 p X1 Y1 X2 Y2 hvv hp hg
    obtain ⟨-, -, p', X1', Y1', X2', Y2', hp', hg', hcC⟩ := wr_cert i.isLt hb hw
    rw [hp] at hp'
    simp only [Option.some.injEq] at hp'
    subst hp'
    rw [hg] at hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg'
    subst h1 h2 h3 h4
    obtain ⟨hY1, hY2⟩ := certC_Y hcC
    subst hY1 hY2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsub, hr⟩, hcc⟩, he⟩, hx2⟩, hx1⟩, hc1⟩, hc2⟩, hrng⟩ := hok
    generalize hrc : decE p = rc at hsub hr hcc he hx2 hx1 hc1 hc2
    obtain ⟨r, cc⟩ := rc
    dsimp only at hsub hr hcc he hx2 hx1 hc1 hc2
    refine ⟨r, cc, hr, hcc, he, ?_, ⟨p, hp, hrc⟩, ?_, s1, m1, s2, m2, hvv, hc1, hc2, hrng⟩
    · rw [evalV_of (conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hp),
        eval_of_sub_nil hsub, outPE_eval hF c]
    · have e2 := eval_of_sub_nil (a := aOf L c) hx2
      have e1 := eval_of_sub_nil (a := aOf L c) hx1
      simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
        Sol.Tc.Poly.eval_const] at e1 e2
      have hx0 : aOf L c 0 = (L.nctaid.pos c.val).x := rfl
      have hy0 : aOf L c 1 = (L.nctaid.pos c.val).y := rfl
      simp only [gB, hg, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, e1, e2, eval_nP hF c,
        eval_mP hF c, hx0, hy0]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · cases hok

/-- An output write of thread `i` of CTA `c` that runs: its cell is C's row `64 cx + r < M`,
columns `64 cy + cc`, `64 cy + cc + 1 < N`, and it writes those two elements' sums, as bf16. -/
theorem out_val (c : Fin L.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all (mvL L c) i)
    {a : Nat} (hr : sw.RunsAt (envV L M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧
      64 * (L.nctaid.pos c.val).x + r < M ∧ 64 * (L.nctaid.pos c.val).y + cc + 1 < N ∧
      a = cAddrE L M N pC c r cc ∧
      sw.val.evalVal (envV L M₀ c i) M₀ =
        some (.pair (.num .bf16 ((CvalT L M₀ c r cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalT L M₀ c r (cc + 1) : 𝕜) : ExtReal 𝕜))) := by
  have hA := inB_ok hF c
  obtain ⟨k, hk⟩ := hWc_ok (mvL L c) i sw hsw
  obtain ⟨b, hb, hbv, hwb⟩ := write_in (Sol.Tc.GemmRunE.mvOf_lt _ _) hk
  obtain ⟨r, cc, hr64, hcc, he, hadr, -, hgb, s1, m1, s2, m2, hvv, hc1, hc2, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    wOK_eval (M₀ := M₀) hF c i hb hwb
  have hgB : gB (aOf L c) i.val (gsE.getD b .unknown) = false := by
    rw [← bv_mvOf _ _ hb]; exact hbv
  obtain ⟨hR, hC⟩ := hgb.mp hgB
  obtain ⟨-, ha, -⟩ := hr
  rw [hadr] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  have hN8 := hF.N8
  refine ⟨r, cc, hr64, by omega, he, hR, by omega, by exact_mod_cast ha.symm, ?_⟩
  obtain ⟨ta, tb, hv, hta, htb⟩ := valVars_eq hvv
  rw [hv]
  simp only [SymTerm.evalVal, Option.bind_eq_bind]
  rw [half_val L M₀ c hA i hta b1 b2 b3 b4 hc1, Option.bind_some, half_val L M₀ c hA i htb b5 b6 b7 b8 hc2,
    Option.bind_some, pack_num]

/-- Every 4-byte cell of CTA `c`'s C tile inside the matrix is written by some thread. -/
theorem cover (c : Fin L.nctaid.size) (r cc : Nat) (hr : r < 64) (hcc : cc < 64) (he : cc % 2 = 0)
    (hR : 64 * (L.nctaid.pos c.val).x + r < M) (hC : 64 * (L.nctaid.pos c.val).y + cc < N) :
    ∃ (i : Fin 128) (sw : SymGlobalWrite), sw ∈ W_all (mvL L c) i ∧
      sw.RunsAt (envV L M₀ c i) M₀ (cAddrE L M N pC c r cc) := by
  have hok := coverOKE_ok
  simp only [coverOKE, beq_iff_eq] at hok
  have hin : 64 * r + cc ∈ outCodesE := by
    rw [← (Sol.Tc.GemmAddrG.msort_perm 12 outCodesE).mem_iff, hok]
    exact List.mem_map.mpr ⟨(64 * r + cc) / 2, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨b, hbr, hb2⟩ := List.mem_flatMap.mp hin
  have hb := List.mem_range.mp hbr
  obtain ⟨w, hw, ht⟩ := List.mem_flatMap.mp hb2
  obtain ⟨t, htr, hta⟩ := List.mem_map.mp ht
  have ht128 := List.mem_range.mp htr
  obtain ⟨r', cc', hr', hcc', -, hadr, ⟨p, hp, hdec⟩, hgb, -⟩ := wOK_eval (M₀ := M₀) hF c ⟨t, ht128⟩ hb hw
  simp only [hp, hdec] at hta
  have h1 : r = r' := by omega
  have h2 : cc = cc' := by omega
  subst h1; subst h2
  have hgB : gB (aOf L c) t (gsE.getD b .unknown) = false := hgb.mpr ⟨hR, by omega⟩
  have hbv : (bv (mvL L c ⟨t, ht128⟩)).getD b true = false := by
    simp only [mvL]; rw [bv_mvOf _ _ hb]; exact hgB
  obtain ⟨k, hk⟩ := of_wb (Sol.Tc.GemmRunE.mvOf_lt _ _) hb hbv hw
  obtain ⟨hw32, hg, -⟩ := wr_cert ht128 hb hw
  refine ⟨⟨t, ht128⟩, w, hW_ok _ (fun i => Sol.Tc.GemmRunE.mvOf_lt _ _) _ k w hk, ?_, hadr, ?_⟩
  · rw [hg]; rfl
  · rw [hw32]
    simp only [Width.bytes, cAddrE]
    have := hF.pC16
    have hN2 : 2 ∣ N := by have := hF.N8; omega
    obtain ⟨u, hu⟩ : 2 ∣ M * N * (L.nctaid.pos c.val).z := Dvd.dvd.mul_right (Dvd.dvd.mul_left hN2 _) _
    obtain ⟨v, hv⟩ : 2 ∣ (64 * (L.nctaid.pos c.val).x + r) * N := Dvd.dvd.mul_left hN2 _
    omega

theorem aBase_eq (c : Fin L.nctaid.size) :
    (aBase (aOf L c) : ℤ) = pA + (8192 * nT) * (L.nctaid.pos c.val).x + (128 * nT) * M * (L.nctaid.pos c.val).z := by
  have h4 := eval_a4 hF c
  have hm := eval_mP hF c
  have hx0 : aOf L c 0 = (L.nctaid.pos c.val).x := rfl
  have hz7 : aOf L c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [Sol.Tc.Poly.eval_atom] at h4
  unfold aBase baseAP
  simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom, hm,
    hx0, hz7]
  have : (0 : ℤ) ≤ (128 * nT) * ((M : ℤ) * (L.nctaid.pos c.val).z) := by positivity
  rw [Int.toNat_of_nonneg (by rw [h4]; push_cast; positivity)]
  linarith

theorem bBase_eq (c : Fin L.nctaid.size) :
    (bBase (aOf L c) : ℤ) = pB + (8192 * nT) * (L.nctaid.pos c.val).y + (128 * nT) * N * (L.nctaid.pos c.val).z := by
  have h5 := eval_a5 hF c
  have hn := eval_nP hF c
  have hy0 : aOf L c 1 = (L.nctaid.pos c.val).y := rfl
  have hz7 : aOf L c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [Sol.Tc.Poly.eval_atom] at h5
  unfold bBase baseBP
  simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom, hn,
    hy0, hz7]
  have : (0 : ℤ) ≤ (128 * nT) * ((N : ℤ) * (L.nctaid.pos c.val).z) := by positivity
  rw [Int.toNat_of_nonneg (by rw [h5]; push_cast; positivity)]
  linarith

/-- The CTA's product at an in-matrix cell is C's element. -/
theorem CvalT_eq (c : Fin L.nctaid.size) {r cc : Nat} (hR : 64 * (L.nctaid.pos c.val).x + r < M)
    (hC : 64 * (L.nctaid.pos c.val).y + cc < N) :
    CvalT L M₀ c r cc = CvalE M₀ M N pA pB (L.nctaid.pos c.val).z (64 * (L.nctaid.pos c.val).x + r)
      (64 * (L.nctaid.pos c.val).y + cc) := by
  have hn := eval_nP hF c
  have hm := eval_mP hF c
  have hx0 : aOf L c 0 = (L.nctaid.pos c.val).x := rfl
  have hy0 : aOf L c 1 = (L.nctaid.pos c.val).y := rfl
  unfold CvalT CvalE
  congr 1
  apply List.map_congr_left
  intro k _
  have hmA : 64 * aOf L c 0 + (r : ℤ) < eval (aOf L c) mP := by rw [hm, hx0]; omega
  have hmB : 64 * aOf L c 1 + (cc : ℤ) < eval (aOf L c) nP := by rw [hn, hy0]; omega
  simp only [Aval, Bval, if_pos hmA, if_pos hmB]
  have e1 : aBase (aOf L c) + 2 * ((64 * nT) * r + k) =
      pA + 2 * ((64 * nT) * (M * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).x + r)) + k) := by
    zify; rw [aBase_eq hF]; ring
  have e2 : bBase (aOf L c) + 2 * ((64 * nT) * cc + k) =
      pB + 2 * ((64 * nT) * (N * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).y + cc)) + k) := by
    zify; rw [bBase_eq hF]; ring
  rw [e1, e2]

omit hF in
/-- The read cells of CTA `c`'s copies that read hold finite bf16 values when all of A and B do. -/
theorem hMb_of (hF : LaunchE L M N pA pB pC)
    (hA : ∀ R k, R < M * L.nctaid.z → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pA + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < N * L.nctaid.z → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pB + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (c : Fin L.nctaid.size) (o q cc : Nat) (ho : o < 128) (hq : q ∈ Sol.Tc.GemmInvG.cpaPos)
    (hsz : szN (aOf L c) o q = 16) (hcc : cc < 8) :
    ∃ r : 𝕜, M₀.load (srcN (aOf L c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)) := by
  have hal := Sol.Tc.GemmAddrE.src_al (inB_ok hF c) ho hq
  obtain ⟨-, hrg⟩ := reads_in hF (c := c) (i := ⟨o, ho⟩) (a := srcN (aOf L c) o q + 2 * cc) (w := .w16)
    ⟨rfl, q, hq, hsz, cc, hcc, rfl⟩
  have h16A := hF.pA16; have h16B := hF.pB16
  simp only [mul_assoc] at hrg
  have hev : (srcN (aOf L c) o q + 2 * cc) % 2 = 0 := by omega
  generalize srcN (aOf L c) o q + 2 * cc = x at hrg hev
  rcases hrg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : x = pA + 2 * ((64 * nT) * ((x - pA) / 2 / (64 * nT)) + (x - pA) / 2 % (64 * nT)) := by
      have := Nat.div_add_mod ((x - pA) / 2) (64 * nT); omega
    rw [hx]
    exact hA _ _ (Nat.div_lt_of_lt_mul (by
      have h2n : x + 2 ≤ pA + 128 * (nT * (M * L.nctaid.z)) := by exact_mod_cast h2
      have h1n : pA ≤ x := by exact_mod_cast h1
      rw [Nat.mul_assoc 64]; omega)) (Nat.mod_lt _ (by have := nT_ge; omega))
  · have hx : x = pB + 2 * ((64 * nT) * ((x - pB) / 2 / (64 * nT)) + (x - pB) / 2 % (64 * nT)) := by
      have := Nat.div_add_mod ((x - pB) / 2) (64 * nT); omega
    rw [hx]
    exact hB _ _ (Nat.div_lt_of_lt_mul (by
      have h2n : x + 2 ≤ pB + 128 * (nT * (N * L.nctaid.z)) := by exact_mod_cast h2
      have h1n : pB ≤ x := by exact_mod_cast h1
      rw [Nat.mul_assoc 64]; omega)) (Nat.mod_lt _ (by have := nT_ge; omega))

omit hF in
/-- `gemm_correctE_all`, asking for finite bf16 values only in the cells the copies read. -/
theorem gemm_memE (hF : LaunchE L M N pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (c : Fin L.nctaid.size) o q cc, o < 128 → q ∈ Sol.Tc.GemmInvG.cpaPos → szN (aOf L c) o q = 16 → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf L c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + (128 * nT) * M * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + (128 * nT) * N * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := L) (M := M) (N := N) (pC := pC)))
    (regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.Tc.Gemm.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < L.nctaid.z → R < M → Cc < N → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (M * N * b + R * N + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalE M₀ M N pA pB b R Cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalE M₀ M N pA pB b R (Cc + 1) : 𝕜) : ExtReal 𝕜))⟩ := by
  intro b R Cc hb hR hCc he
  have hMh := hF.Mhi; have hNh := hF.Nhi; have hN8 := hF.N8
  let cid : Dim3 := ⟨R / 64, Cc / 64, b⟩
  have hcx : cid.x < L.nctaid.x := by simp only [cid]; omega
  have hcy : cid.y < L.nctaid.y := by simp only [cid]; omega
  have hcz : cid.z < L.nctaid.z := hb
  let c0 : Fin L.nctaid.size := ⟨dim3Flat L.nctaid cid, dim3Flat_lt hcx hcy hcz⟩
  have hpos : L.nctaid.pos c0.val = cid := dim3_pos_flat hcx hcy hcz
  have hR0 : 64 * (L.nctaid.pos c0.val).x + R % 64 < M := by rw [hpos]; simp only [cid]; omega
  have hC0 : 64 * (L.nctaid.pos c0.val).y + Cc % 64 < N := by rw [hpos]; simp only [cid]; omega
  obtain ⟨i, sw, hsw, hrun0⟩ := cover (M₀ := M₀) hF c0 (R % 64) (Cc % 64) (by omega) (by omega) (by omega) hR0 hC0
  have haddr : cAddrE L M N pC c0 (R % 64) (Cc % 64) = pC + 2 * (M * N * b + R * N + Cc) := by
    simp only [cAddrE, hpos, cid]
    rw [show 64 * (R / 64) + R % 64 = R by omega, show 64 * (Cc / 64) + Cc % 64 = Cc by omega]
  rw [haddr] at hrun0
  obtain ⟨-, hw, -⟩ := gemm_grid hF hM16 hMb hdisj hle8 hregA hregB hcut regs hrun hfin
  obtain ⟨c', i', sw', v, hsw', hwd, hrun', hrd, hag⟩ := hw c0 i sw _ hsw hrun0
  obtain ⟨hw32, -, -, -⟩ := runs_at hF hsw hrun0
  obtain ⟨r', cc', hr', hcc', he', hR', hC', ha', hval⟩ := out_val hF c' i' hsw' hrun'
  obtain ⟨hx', hy', hz'⟩ := dim3_pos_lt c'.isLt
  simp only [cAddrE] at ha'
  have hN : 0 < N := by omega
  obtain ⟨h1, h2⟩ := split_eq (N := N) (by omega) (by omega)
    (show N * (M * (L.nctaid.pos c'.val).z + (64 * (L.nctaid.pos c'.val).x + r')) +
      (64 * (L.nctaid.pos c'.val).y + cc') = N * (M * b + R) + Cc by
        have : M * N * (L.nctaid.pos c'.val).z + (64 * (L.nctaid.pos c'.val).x + r') * N +
          (64 * (L.nctaid.pos c'.val).y + cc') = M * N * b + R * N + Cc := by omega
        linarith [this, show N * (M * (L.nctaid.pos c'.val).z + (64 * (L.nctaid.pos c'.val).x + r')) =
          M * N * (L.nctaid.pos c'.val).z + (64 * (L.nctaid.pos c'.val).x + r') * N by ring,
          show N * (M * b + R) = M * N * b + R * N by ring])
  obtain ⟨h3, h4⟩ := split_eq (N := M) (by omega) (by omega) h1
  rw [CvalT_eq hF c' hR' (by omega), CvalT_eq hF c' hR' (by omega), h3, h4,
    show 64 * (L.nctaid.pos c'.val).y + (cc' + 1) = Cc + 1 by omega, h2] at hval
  rw [hw32] at hrd hag
  rw [hrd, (hag _ hval).eq_of_pair]

omit hF in
/-- **The GEMM kernel computes `C_b = A_b·B_bᵀ` for any `M × N` with `N` a multiple of 8, `K = (64 * nT)`.**
Take a grid of `⌈M/64⌉ × ⌈N/64⌉ × l` CTAs (at most 128 each), `l` batches stored one after another:
A row-major `M × (64 * nT)` per batch at `pA`, B row-major `N × (64 * nT)` per batch at `pB`, C row-major
`M × N` per batch at `pC`, the bases 16-byte aligned (`LaunchE`). Once every thread of every CTA has
finished, batch `b`'s C cell at row `R < M`, columns `Cc`, `Cc + 1 < N` (even `Cc`) holds the pair of
bf16 values: row `R` of batch `b` of A against rows `Cc` and `Cc + 1` of batch `b` of B, summed over
the (64 * nT) columns in the exact arithmetic of TensorLean's semantics (`CvalE`). The edge tiles' threads
skip their stores past `M` and `N`, and their copies past the matrix read nothing and fill zeros.
Hypotheses on global memory at launch: 16-bit loads fit 16 bits, A and B hold finite bf16 values,
cells are disjoint and at most 8 bytes, A and B lie outside C, and no cell straddles C's bounds. -/
theorem gemm_correctE_all (hF : LaunchE L M N pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < M * L.nctaid.z → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pA + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < N * L.nctaid.z → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pB + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + (128 * nT) * M * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + (128 * nT) * N * L.nctaid.z ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := L) (M := M) (N := N) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := L) (M := M) (N := N) (pC := pC)))
    (regs : Fin L.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init Sol.Tc.Gemm.body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < L.nctaid.z → R < M → Cc < N → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (M * N * b + R * N + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalE M₀ M N pA pB b R Cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalE M₀ M N pA pB b R (Cc + 1) : 𝕜) : ExtReal 𝕜))⟩ :=
  gemm_memE hF hM16 (hMb_of hF hA hB) hdisj hle8 hregA hregB hcut regs hrun hfin

end

end Sol.Tc.GemmOutE
