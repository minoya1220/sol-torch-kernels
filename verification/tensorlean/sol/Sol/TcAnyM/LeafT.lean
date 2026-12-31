import Sol.TcAnyM.FragT
import Sol.TcAnyM.SrcVT

/-! # An `mma` product for `T` tiles

The product of the `mma` at site `s`, occurrence `n < T`, output element `j` of lane `l` of warp `w`:
row `RAs s w + r` of the CTA's A tile against row `RBs s w + cc + 8 boS s` of its B tile over the 16
columns `64 n + 16 clsOf s` on, `(r, cc)` the element's place (`leaf_eqT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.GridBridge
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.Tc.Poly

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A bf16 cell's value (0 if none). -/
def bfT (M₀ : Mem 𝕜) (a : Nat) : 𝕜 := realOf (FP.ofVal .bf16 ((M₀.load a .w16).getD (.int 0)))

/-- Element `(r, k)` of a tile at byte `base`, rows of `64 T` bf16 values. -/
def AvT (M₀ : Mem 𝕜) (base : Int) (T r k : Nat) : 𝕜 := bfT M₀ (base + 2 * (64 * T * r + k)).toNat

theorem tileK_eq {T s na n : Nat} (h : na + pref s = n) (hn : n < T) : tileK T s na = n := by
  unfold tileK; unfold pref at h; split_ifs at h ⊢ <;> omega

theorem laneOf_valT (i : Fin 128) {l : Nat} (hl : l < 32) :
    (laneOf i l).val / 32 = i.val / 32 ∧ (laneOf i l).val % 32 = l := by
  simp only [laneOf]; omega

section Ops
variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T : Nat)

theorem E1_opT (i : Fin 128) {s n : Nat} {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) {role j : Nat} {t : SymTerm}
    (hr : role = 7 ∨ role = 8) (hj : j < 4) (ht : opTerm role j (As, Bs, Cs) = some t) {sa ja na : Nat}
    (hc : chosenT t = some (tcVar sa 4 ja na)) (hja : ja < 16) :
    E1 L M₀ c M T i (tcVar s role j n) = some (ldmV L M₀ c M T i.val sa ja na) := by
  obtain ⟨-, -, -, hrA, hrB, -⟩ := mmaShapeX hl
  have hrow : rowOpT t = true := by
    simp only [opTerm] at ht
    rcases hr with rfl | rfl
    · simp only [if_true] at ht; exact hrA t (List.mem_of_getElem? ht)
    · simp only [show (8 : Nat) ≠ 7 by omega, if_false, if_true] at ht; exact hrB t (List.mem_of_getElem? ht)
  obtain ⟨h1, h2, h3⟩ := tcVar_p role j n (by omega) (by omega)
  simp only [E1, tcVar, h1, h2, h3]
  rw [if_pos (by omega), hl, Option.bind_some]
  rw [ht, Option.bind_some]
  unfold rowOpT at hrow
  split at hrow
  · rename_i x y hi hsel
    simp only [Bool.and_eq_true] at hrow
    obtain ⟨s1, j1, n1, hx⟩ := E0_rowT L M₀ c M T i hrow.1
    obtain ⟨s2, j2, n2, hy⟩ := E0_rowT L M₀ c M T i hrow.2
    obtain ⟨a1, b1, ha⟩ := ldmV_pairT L M₀ c M T i.val s1 j1 n1
    obtain ⟨a2, b2, hb⟩ := ldmV_pairT L M₀ c M T i.val s2 j2 n2
    rw [ha] at hx; rw [hb] at hy
    rw [selVarT_eval hsel hx hy]
    simp only [chosenT, hsel, Option.map_some, Option.some.injEq] at hc
    have h4 := tcVar_p 4 ja na (by omega) hja
    have hE : E0 L M₀ c M T i (tcVar sa 4 ja na) = some (ldmV L M₀ c M T i.val sa ja na) := by
      have : ¬ (sa = Sol.TcKS.GemmRun.shflSite ∧ 4 + 16 * ja + 256 * na ≤ 1) := by omega
      simp only [E0, tcVar, w0, this, if_false, h4.1, if_true, h4.2.1, h4.2.2]
    cases hi <;> simp only [Bool.false_eq_true, if_false, if_true] at hc ⊢ <;> rw [hc] <;> exact hE
  · cases hrow

theorem fragC_eqT (i : Fin 128) {s n : Nat} {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) {l e : Nat} (he : e < 4) :
    fragC L M₀ c M T i s n l e = 0 := by
  obtain ⟨-, -, hlen, -, -, hz⟩ := mmaShapeX hl
  simp only at hlen hz
  have hjl : e < Cs.length := by omega
  have hz' := hz _ (List.getElem_mem hjl)
  obtain ⟨h1, h2, h3⟩ := tcVar_p 9 e n (by omega) (by omega)
  have hE : ∀ i', E1 L M₀ c M T i' (tcVar s 9 e n) = some (.int 0) := by
    intro i'
    unfold E1 tcVar
    simp only []
    rw [h1, if_pos (by omega), h3, hl, Option.bind_some, h2]
    simp only [opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false,
      List.getElem?_eq_getElem hjl, Option.bind_some]
    revert hz'
    cases Cs[e] <;> simp [isZeroT, SymTerm.evalVal]
  simp only [fragC, hE, Option.getD_some, ofVal_zeroT, realOf_coeT]

end Ops

/-! ## The products -/

theorem a_arithT : ∀ r, r < 16 → ∀ k, k < 16 → Sol.Tc.laneA r k < 32 ∧ Sol.Tc.idxA r k < 8 ∧
    roA (8 * (Sol.Tc.idxA r k / 2) + Sol.Tc.laneA r k / 4) = r ∧
    coA (8 * (Sol.Tc.idxA r k / 2) + Sol.Tc.laneA r k / 4) + (2 * (Sol.Tc.laneA r k % 4) + Sol.Tc.idxA r k % 2) = k ∧
    8 * (Sol.Tc.idxA r k / 2) + Sol.Tc.laneA r k / 4 < 32 := by decide

theorem b_arithT : ∀ bo, bo = 0 ∨ bo = 2 → ∀ cc, cc < 8 → ∀ k, k < 16 → Sol.Tc.laneB k cc < 32 ∧ Sol.Tc.idxB k cc < 4 ∧
    roB (8 * (bo + Sol.Tc.idxB k cc / 2) + Sol.Tc.laneB k cc / 4) = cc + 8 * bo ∧
    coB (8 * (bo + Sol.Tc.idxB k cc / 2) + Sol.Tc.laneB k cc / 4) + (2 * (Sol.Tc.laneB k cc % 4) + Sol.Tc.idxB k cc % 2) = k ∧
    8 * (bo + Sol.Tc.idxB k cc / 2) + Sol.Tc.laneB k cc / 4 < 32 := by
  intro bo hbo; rcases hbo with rfl | rfl <;> decide

theorem foldl_congrT {α β : Type} {f g : α → β → α} : ∀ (l : List β) (a : α),
    (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a x (by simp)]
    exact foldl_congrT l _ (fun acc y hy => h acc y (by simp [hy]))

/-- What `opInvX` says, unpacked. -/
theorem op_infoT {M s n : Nat} {As Bs Cs : List SymTerm} (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) :
    ∃ k : OpK, (∀ j < 4, ∃ t, As[j]? = some t ∧ chosenT t = some (tcVar k.sa 4 j k.na)) ∧
      (∀ j < 2, ∃ t, Bs[j]? = some t ∧ chosenT t = some (tcVar k.sb 4 (k.bo + j) k.nb)) ∧
      (k.bo = 0 ∨ k.bo = 2) ∧ k.sa ∈ ldSites ∧ k.sb ∈ ldSites ∧ IsAs k.sa = true ∧ IsAs k.sb = false ∧
      k.na + pref k.sa = n ∧ k.nb + pref k.sb = n ∧ k.bo = boS s ∧
      (∀ w < 4, RowT k.sa (32 * w) = RAs s w ∧ RowT k.sb (32 * w) = RBs s w ∧
        ColT k.sa (32 * w) = 16 * clsOf s ∧ ColT k.sb (32 * w) = 16 * clsOf s) ∧ clsOf s < 4 := by
  obtain ⟨k, -, hd⟩ := opInvX hl
  simp only [opDescB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hbo⟩, hsa⟩, hsb⟩, hia⟩, hib⟩, hna⟩, hnb⟩, -⟩, hbs⟩, hrow⟩, hcl⟩ := hd
  refine ⟨k, fun j hj => ?_, fun j hj => ?_, by simpa using hbo, hsa, hsb, hia, hib, hna, hnb, hbs,
    fun w hw => ?_, hcl⟩
  · have := hA j hj
    rcases h : As[j]? with _ | t
    · rw [h] at this; cases this
    · rw [h] at this; exact ⟨t, rfl, by simpa using this⟩
  · have := hB j hj
    rcases h : Bs[j]? with _ | t
    · rw [h] at this; cases this
    · rw [h] at this; exact ⟨t, rfl, by simpa using this⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrow w hw
    exact ⟨h1, h2, h3, h4⟩

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M : Nat} (hM : Mroom M) (h9T : 9 ≤ T) (h4 : T ≤ 1000)
include hF hz h9 hok hsok hM h9T h4

/-- Row `jj` (of 32), column `col` of warp `w`'s `ldmatrix` at site `sa`, occurrence `na`, read for
tile `n`: of A's tile when `sa` reads A, else of B's, the cell of row `RowT sa (32 w + jj)`, column
`64 n + ColT sa (32 w + jj) + col`. -/
theorem rowV_at (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {sa na n w jj col : Nat} (hs : sa ∈ ldSites)
    (hna : na + pref sa = n) (hn : n < T) (hw : w < 4) (hjj : jj < 32) :
    ∃ addr : Nat, rowV L M₀ c M T sa na w jj col = (M₀.load addr .w16).getD (.int 0) ∧
      (addr : Int) = eval (aOfT L T c) (if IsAs sa then baseAT else baseBT) +
        2 * (64 * T * RowT sa (32 * w + jj) + (64 * n + ColT sa (32 * w + jj) + col)) := by
  obtain ⟨hlt1, hlt2⟩ := ldOC_lt (s := sa) (t := w * 32 + jj) (by simpa using hs) (by omega)
  obtain ⟨hla, -, -⟩ := layout_at hs hw hjj
  have hcp : (8 * tileK T sa na + (ldOC sa (w * 32 + jj)).2) % (8 * T) = 8 * n + (ldOC sa (w * 32 + jj)).2 := by
    rw [tileK_eq hna hn]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, by simp only [rowV]; rw [hcp], ?_⟩
  have hsrc := srcV_exact hF hz h9 hok hsok hM h9T h4 M₀ c ⟨(ldOC sa (w * 32 + jj)).1 % 128, Nat.mod_lt _ (by omega)⟩
    (cp := 8 * n + (ldOC sa (w * 32 + jj)).2) (by unfold n_cp; omega)
  simp only at hsrc
  rw [show (8 * n + (ldOC sa (w * 32 + jj)).2) % 8 = (ldOC sa (w * 32 + jj)).2 by omega,
    show (8 * n + (ldOC sa (w * 32 + jj)).2) % 4 = (ldOC sa (w * 32 + jj)).2 % 4 by omega,
    show (8 * n + (ldOC sa (w * 32 + jj)).2) / 8 = n by omega] at hsrc
  have q1 : (ldOC sa (w * 32 + jj)).1 % 128 / 8 = (ldOC sa (w * 32 + jj)).1 / 8 := by rw [Nat.mod_eq_of_lt hlt1]
  have q2 : (ldOC sa (w * 32 + jj)).1 % 128 % 8 = (ldOC sa (w * 32 + jj)).1 % 8 := by rw [Nat.mod_eq_of_lt hlt1]
  rw [q1, q2] at hsrc
  have hiff : ((ldOC sa (w * 32 + jj)).2 < 4) = (IsAs sa = true) := by
    rw [show w * 32 + jj = 32 * w + jj by ring]; exact propext hla
  have eR : RowT sa (32 * w + jj) = 16 * ((ldOC sa (w * 32 + jj)).2 % 4) + (ldOC sa (w * 32 + jj)).1 / 8 := by
    unfold RowT; rw [show 32 * w + jj = w * 32 + jj by ring]
  have eC : ColT sa (32 * w + jj) = 8 * ((ldOC sa (w * 32 + jj)).1 % 8) := by
    unfold ColT; rw [show 32 * w + jj = w * 32 + jj by ring]
  push_cast
  rw [hsrc, eR, eC]
  have hb : (if (ldOC sa (w * 32 + jj)).2 < 4 then baseAT else baseBT) = (if IsAs sa = true then baseAT else baseBT) := by
    simp only [hiff]
  rw [hb]
  generalize (ldOC sa (w * 32 + jj)).2 = q
  generalize (ldOC sa (w * 32 + jj)).1 = o
  push_cast
  ring

/-- A fragment element of lane `l`, register half `e`, of the `mma` operand read from `ldmatrix`
site `sa`, occurrence `na`, register `jb + e / 2`: the cell `rowV_at` names. -/
theorem frag_at (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat} {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) (hn : n < T) {role sa na jb : Nat}
    (hr : role = 7 ∨ role = 8) (hs : sa ∈ ldSites) (hna : na + pref sa = n)
    (hjb : jb + (if role = 7 then 4 else 2) ≤ 4)
    (hop : ∀ j < (if role = 7 then 4 else 2), ∃ t, opTerm role j (As, Bs, Cs) = some t ∧
      chosenT t = some (tcVar sa 4 (jb + j) na))
    {l e : Nat} (hl32 : l < 32) (he : e < 2 * (if role = 7 then 4 else 2)) :
    ∃ addr : Nat, realOf (PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (e % 2 = 1))
        ((E1 L M₀ c M T (laneOf i l) (tcVar s role (e / 2) n)).getD (.int 0))) = bfT M₀ addr ∧
      (addr : Int) = eval (aOfT L T c) (if IsAs sa then baseAT else baseBT) +
        2 * (64 * T * RowT sa (32 * (i.val / 32) + (8 * (jb + e / 2) + l / 4)) +
          (64 * n + ColT sa (32 * (i.val / 32) + (8 * (jb + e / 2) + l / 4)) + ((2 * (l % 4) + e % 2 : Nat) : Int))) := by
  have hj4 : e / 2 < (if role = 7 then 4 else 2) := by omega
  have hj4' : e / 2 < 4 := by split at hj4 <;> omega
  obtain ⟨t, ht, hc⟩ := hop (e / 2) hj4
  have hE := E1_opT L M₀ c M T (laneOf i l) hl hr hj4' ht hc (by split at hj4 <;> omega)
  obtain ⟨hw, hl'⟩ := laneOf_valT i hl32
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨a0, ha0, he0⟩ := rowV_at hF hz h9 hok hsok hM h9T h4 M₀ c (col := 2 * (l % 4)) hs hna hn hw4
    (jj := 8 * (jb + e / 2) + l / 4) (by split at hj4 <;> omega)
  obtain ⟨a1, ha1, he1⟩ := rowV_at hF hz h9 hok hsok hM h9T h4 M₀ c (col := 2 * (l % 4) + 1) hs hna hn hw4
    (jj := 8 * (jb + e / 2) + l / 4) (by split at hj4 <;> omega)
  simp only [hE, Option.getD_some, ldmV, Sol.Tc.ldx4Val, hw, hl']
  rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
  · refine ⟨a0, ?_, by rw [he0, h2, Nat.add_zero]⟩
    simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, show ¬ (0 = 1) by omega, decide_false,
      Bool.false_eq_true, if_false, Option.bind_some, ha0, bfT]
  · refine ⟨a1, ?_, by rw [he1, h2]⟩
    simp only [h2, PtxSem.Semantics.Tc.elemOfCell, Val.half, decide_true, if_true, Option.bind_some, ha1, bfT]

set_option maxRecDepth 20000 in
/-- **An `mma` product.** Thread `i`'s output element `j` of the `mma` at site `s`, occurrence `n < T`:
row `RAs s w + r` of A's tile against row `RBs s w + cc + 8 boS s` of B's over columns `64 n + 16 clsOf s`
to `+ 15`, `w = i / 32`, `(r, cc)` the element's place. -/
theorem leaf_eqT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {s n : Nat} {As Bs Cs : List SymTerm}
    (hl : (TLx M).mma.lookup (s, n) = some (As, Bs, Cs)) (hn : n < T) {j : Nat} (hj : j < 4) :
    Sol.Tc.mmaAcc (fragA L M₀ c M T i s n) (fragB L M₀ c M T i s n) (fragC L M₀ c M T i s n) (i.val % 32) j =
      (List.range 16).foldl (fun acc kk => acc +
        AvT M₀ (eval (aOfT L T c) baseAT) T (RAs s (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1)
          (64 * n + 16 * clsOf s + kk) *
        AvT M₀ (eval (aOfT L T c) baseBT) T (RBs s (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boS s)
          (64 * n + 16 * clsOf s + kk)) 0 := by
  obtain ⟨k, hA, hB, hbo, hsa, hsb, hia, hib, hna, hnb, hbs, hrow, hcl⟩ := op_infoT hl
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨rA, rB, cA, cB⟩ := hrow (i.val / 32) hw4
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  unfold Sol.Tc.mmaAcc
  rw [fragC_eqT L M₀ c M T i hl hj]
  apply foldl_congrT
  intro acc kk hk'
  have hk16 : kk < 16 := List.mem_range.mp hk'
  generalize hR : (MmaShape.cAt (i.val % 32) j).1 = r at hr ⊢
  generalize hC : (MmaShape.cAt (i.val % 32) j).2 = cc at hc8 ⊢
  obtain ⟨la, ia, ra, ca, ua⟩ := a_arithT r hr kk hk16
  obtain ⟨lb, ib, rb, cb, ub⟩ := b_arithT k.bo hbo cc hc8 kk hk16
  have hopA : ∀ j' < (if 7 = 7 then 4 else 2), ∃ t, opTerm 7 j' (As, Bs, Cs) = some t ∧
      chosenT t = some (tcVar k.sa 4 (0 + j') k.na) := by
    intro j' hj'
    obtain ⟨t, ht, hc⟩ := hA j' (by simpa using hj')
    exact ⟨t, by simpa [opTerm] using ht, by simpa using hc⟩
  have hopB : ∀ j' < (if 8 = 7 then 4 else 2), ∃ t, opTerm 8 j' (As, Bs, Cs) = some t ∧
      chosenT t = some (tcVar k.sb 4 (k.bo + j') k.nb) := by
    intro j' hj'
    obtain ⟨t, ht, hc⟩ := hB j' (by simpa using hj')
    exact ⟨t, by simpa [opTerm] using ht, hc⟩
  obtain ⟨aA, hfa, heA⟩ := frag_at hF hz h9 hok hsok hM h9T h4 M₀ c i hl hn (Or.inl rfl) hsa hna (by simp) hopA la
    (by simp; omega)
  obtain ⟨aB, hfb, heB⟩ := frag_at hF hz h9 hok hsok hM h9T h4 M₀ c i hl hn (Or.inr rfl) hsb hnb (by simp; omega) hopB lb
    (by simp; omega)
  have eA : bfT M₀ aA = AvT M₀ (eval (aOfT L T c) baseAT) T (RAs s (i.val / 32) + r) (64 * n + 16 * clsOf s + kk) := by
    simp only [AvT]
    rw [← Int.toNat_natCast aA, heA, hia, if_pos rfl]
    obtain ⟨-, hlay, -⟩ := layout_at hsa hw4 ua
    obtain ⟨e1, e2⟩ := hlay hia
    try simp only [Nat.zero_add]
    rw [e1, e2, rA, cA, ra]
    apply congrArg (fun z : Int => bfT M₀ z.toNat)
    have ca' : ((coA (8 * (Sol.Tc.idxA r kk / 2) + Sol.Tc.laneA r kk / 4) : Nat) : Int) +
        ((2 * (Sol.Tc.laneA r kk % 4) + Sol.Tc.idxA r kk % 2 : Nat) : Int) = (kk : Int) := by exact_mod_cast ca
    push_cast at ca' ⊢; linear_combination 2 * ca'
  have eB : bfT M₀ aB = AvT M₀ (eval (aOfT L T c) baseBT) T (RBs s (i.val / 32) + cc + 8 * boS s)
      (64 * n + 16 * clsOf s + kk) := by
    simp only [AvT]
    rw [← Int.toNat_natCast aB, heB, hib]
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨-, -, hlay⟩ := layout_at hsb hw4 ub
    obtain ⟨e1, e2⟩ := hlay hib
    rw [e1, e2, rB, cB, rb]
    have cb' : ((coB (8 * (k.bo + Sol.Tc.idxB kk cc / 2) + Sol.Tc.laneB kk cc / 4) : Nat) : Int) +
        ((2 * (Sol.Tc.laneB kk cc % 4) + Sol.Tc.idxB kk cc % 2 : Nat) : Int) = (kk : Int) := by exact_mod_cast cb
    rw [hbs] at cb' ⊢
    apply congrArg (fun z : Int => bfT M₀ z.toNat)
    push_cast at cb' ⊢; linear_combination 2 * cb'
  show acc + fragA L M₀ c M T i s n _ _ * fragB L M₀ c M T i s n _ _ = _
  simp only [fragA, fragB]
  rw [hfa, hfb, eA, eB]

end Launch

end Sol.TcAnyM.ThreadM
