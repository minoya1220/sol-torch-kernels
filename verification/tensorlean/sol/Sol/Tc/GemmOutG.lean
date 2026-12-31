import Sol.Tc.GemmGridG
import Sol.Tc.GemmFragG
import Sol.Tc.GemmOutTabG
import Sol.Tc.GemmCoverG

/-! # The GEMM's function

Each output write stores, for its row `r` and columns `cc`, `cc + 1`, the bf16 of the exact sums of
row `r` of A against rows `cc` and `cc + 1` of B (`out_val`); every cell of the C tile is written
(`cover`); with the grid theorem, the final memory holds those values (`gemm_correct_all`). -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmFragG Sol.Tc.GemmGridG
open Sol.Tc.Poly (pev eval InB sub add scale mul atom const)
open Checks

variable [GK] [Checks]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem pack_num {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (q : PackTy) (f g : Spec.Numerics.FloatFormat) (x y : ExtReal 𝕜) :
    Fn2.evalVal env M (.pack q) (.num f x) (.num g y) = some (.pair (.num f x) (.num g y)) := by
  cases q <;> rfl

theorem leaves_prod : ∀ {t : SymTerm}, addTree t = true → ∀ v ∈ leaves t, ∃ s p, v = .warpValue s p 0 ∧ p % 16 = 6
  | .const _, _, v, hv => by simp [leaves] at hv
  | .unknown, _, v, hv => by simp [leaves] at hv
  | .var x, h, v, hv => by
    simp only [leaves, List.mem_singleton] at hv; subst hv
    unfold addTree at h
    split at h <;> simp_all
  | .app1 _ _, _, v, hv => by simp [leaves] at hv
  | .app2 f a b, h, v, hv => by
    have hab : addTree a = true ∧ addTree b = true := by
      unfold addTree at h; split at h <;> simp_all
    simp only [leaves, List.mem_append] at hv
    rcases hv with hv | hv
    · exact leaves_prod hab.1 v hv
    · exact leaves_prod hab.2 v hv
  | .app3 _ _ _ _, _, v, hv => by simp [leaves] at hv

/-- A tree with leaves has a float value. -/
theorem tree_num {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {f : Var → 𝕜} {t : SymTerm} (h : addTree t = true)
    (hl : ∀ v ∈ leaves t, env v = some (.num .fp32 (f v : ExtReal 𝕜))) (hne : leaves t ≠ []) :
    t.evalVal env M = some (.num .fp32 ((((leaves t).map f).sum : 𝕜) : ExtReal 𝕜)) := by
  cases t with
  | var v => simpa [leaves, SymTerm.evalVal] using hl v (by simp [leaves])
  | app2 f2 a b =>
    have hx : ∃ m : FMods, f2 = .fbin .add m .f32 ∧ m.sat = false ∧ addTree a = true ∧ addTree b = true := by
      unfold addTree at h
      split at h
      all_goals first
        | (rename_i m a' b' he
           obtain ⟨h1, h2, h3⟩ := he
           simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
           exact ⟨m, h1, h.1.1, h2 ▸ h.1.2, h3 ▸ h.2⟩)
        | simp_all
    obtain ⟨m, rfl, hm, ha, hb⟩ := hx
    obtain ⟨u, hu, hsu⟩ := tree_eval (M := M) a ha (fun v hv => hl v (by simp [leaves, hv]))
    obtain ⟨w, hw, hsw⟩ := tree_eval (M := M) b hb (fun v hv => hl v (by simp [leaves, hv]))
    simp only [SymTerm.evalVal, Option.bind_eq_bind]
    rw [hu, Option.bind_some, hw, Option.bind_some,
      PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M .add m hm .f32 rfl, hsu, hsw]
    simp [leaves, FP.bin, FP.add, FTy.fmt, List.sum_append]
  | const z => simp [leaves] at hne
  | unknown => simp [leaves] at hne
  | app1 _ _ => simp [leaves] at hne
  | app3 _ _ _ _ => simp [leaves] at hne

variable (Lg : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin Lg.nctaid.size)

/-- A product item's value, thread `o`'s. -/
def prodF (o : Fin 128) : Var → 𝕜
  | .warpValue s p 0 => Sol.Tc.mmaAcc (fragA Lg M₀ c o s (p / 256)) (fragB Lg M₀ c o s (p / 256))
      (fragC Lg M₀ c o s (p / 256)) (o.val % 32) (p / 16 % 16)
  | _ => 0

theorem foldl_add_sum {f : Nat → 𝕜} : ∀ (l : List Nat) (a : 𝕜), l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_sum l]; ring

theorem rowT_get {s n w : Nat} (hs : mmaSites.idxOf s < 32) (hn : n < nT) (hw : w < 4) :
    (rowTG.getD (kIdx s n) []).getD w (0, 0, 0) = (RAf s n w, RBf s n w, boF s n) := by
  have h : rowTG = (List.range (32 * nT)).map fun ki => (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
      RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w, boF (mmaSites.getD (ki % 32) 0) (ki / 32)) := by
    simpa [rowTOK] using rowTOK_ok
  have hk : kIdx s n < (32 * nT) := by simp only [kIdx]; omega
  have hlen : mmaSites.length = 32 := mmaSites_len
  have hm : mmaSites[kIdx s n % 32]?.getD 0 = s := by
    have : kIdx s n % 32 = mmaSites.idxOf s := by simp only [kIdx]; omega
    rw [this, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_idxOf]
  have hn' : kIdx s n / 32 = n := by simp only [kIdx]; omega
  rw [h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, List.getElem?_range hw, hm, hn']

/-- A product leaf of writer `o`: row `r` of the CTA's A tile against row `cc` of its B tile over
its k-chunk. -/
theorem leaf_prod (ha : InB Bd (aOf Lg c)) (o : Fin 128) {v : Var} {r cc ch : Nat}
    (h : leafRC o.val v = some (r, cc, ch)) :
    prodF Lg M₀ c o v = ((List.range 16).map fun k => Aval M₀ (aBase (aOf Lg c)) r (16 * ch + k) *
      Bval M₀ (bBase (aOf Lg c)) cc (16 * ch + k)).sum := by
  cases v with
  | warpValue s p m =>
    cases m with
    | succ m => simp [leafRC] at h
    | zero =>
      simp only [leafRC] at h
      split_ifs at h with hc
      obtain ⟨h6, hj, hsome, hsi, hn⟩ := hc
      rw [rowT_get hsi hn (by omega)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨⟨As, Bs, Cs⟩, hl⟩ := Option.isSome_iff_exists.mp hsome
      simp only [prodF]
      rw [prod_eq Lg M₀ c ha o hl hj, foldl_add_sum, zero_add, MmaShape.cAt_spec _ (by omega) _ hj]
  | _ => simp [leafRC] at h

theorem sum_flatMap' {α : Type} (f : α → List 𝕜) : ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => by simp
  | a :: l => by simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap' f l]

/-- The CTA's product: row `r` of its A tile against row `cc` of its B tile over all (64 * nT) columns,
exactly. -/
def CvalT (r cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => Aval M₀ (aBase (aOf Lg c)) r k * Bval M₀ (bBase (aOf Lg c)) cc k).sum

theorem perm16 {l : List Nat} (hlen : l.length = (4 * nT)) (hc : ∀ ch < (4 * nT), l.count ch = 1) : l.Perm (List.range (4 * nT)) := by
  have hsub : (List.range (4 * nT)).Subperm l := by
    rw [List.subperm_ext_iff]
    intro x hx
    have hx16 := List.mem_range.mp hx
    rw [List.count_eq_one_of_mem (List.nodup_range) hx, hc x hx16]
  exact (hsub.perm_of_length_le (by simp [hlen])).symm

/-- An output column: its tree's sum is `Cval r cc`. -/
theorem cell_sum (ha : InB Bd (aOf Lg c)) {t s m r cc : Nat} (h : cellOK t s m r cc = true) {o : Nat} {T : SymTerm}
    (hsrc : srcTree t s m = some (o, T)) (ho : o < 128) :
    ((leaves T).map (prodF Lg M₀ c ⟨o, ho⟩)).sum = CvalT Lg M₀ c r cc := by
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := h
  let ch : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let G : Nat → 𝕜 := fun c' => ((List.range 16).map fun k => Aval M₀ (aBase (aOf Lg c)) r (16 * c' + k) *
    Bval M₀ (bBase (aOf Lg c)) cc (16 * c' + k)).sum
  have hpt : ∀ v ∈ leaves T, prodF Lg M₀ c ⟨o, ho⟩ v = G (ch v) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [leaf_prod Lg M₀ c ha ⟨o, ho⟩ hrc]
    simp [ch, G, hrc]
  rw [List.map_congr_left hpt, show (fun a => G (ch a)) = G ∘ ch from rfl, ← List.map_map]
  have hperm : ((leaves T).map ch).Perm (List.range (4 * nT)) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [ch] using hcnt c' (List.mem_range.mpr hc'))
  rw [(hperm.map G).sum_eq, CvalT, range256, List.map_flatMap, sum_flatMap']
  simp [G, List.map_map, Function.comp_def]

theorem srcTree_o {t s m o : Nat} {T : SymTerm} (h : srcTree t s m = some (o, T)) : o < 128 := by
  unfold srcTree at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact Nat.mod_lt _ (by omega)
  · cases h

theorem ldVar_eq {t : SymTerm} {s m : Nat} (h : ldVar t = some (s, m)) :
    ∃ md : FMods, md.sat = false ∧
      t = .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m)) := by
  unfold ldVar at h
  split at h
  · rename_i md s' m'
    split_ifs at h with hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨md, by simpa using hs, rfl⟩
  · cases h

theorem valVars_eq {v : SymTerm} {s1 m1 s2 m2 : Nat} (h : valVars v = some ((s1, m1), (s2, m2))) :
    ∃ a b, v = .app2 (.pack .b32) a b ∧ ldVar a = some (s1, m1) ∧ ldVar b = some (s2, m2) := by
  unfold valVars at h
  split at h
  · rename_i a b
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, b, rfl, hx, hy⟩
    · cases h
  · cases h

set_option maxRecDepth 100000 in
/-- Every output write is one of `wrLitG`. -/
theorem in_wrLit {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (h : sw ∈ writesAt iex decAllG gemmS k) :
    (sw.addr, sw.val) ∈ wrLitG := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : (wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val) = true := by
    have h0 := wrLitOK_ok
    unfold wrLitOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hm
  have hq' : q < wrLitG.length := by omega
  have := hall (wrLitG[q], (l1 ++ l2 ++ l3 ++ l4)[q]) (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  simp only [Bool.and_eq_true, symTermEq_iff] at this
  rw [← this.1, ← this.2]
  exact List.getElem_mem hq'

theorem outPart_all (a : Nat) (ha : a < 8) : outPart a = true := outPart_ok a ha

/-! ## Addresses and values at the launch -/

section
variable {Lg M₀}
variable {pA pB pC : Nat}
open Sol.Tc.GemmLaunchG Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

/-- C's element at global row `R`, column `Cc`: row `R` of A against row `Cc` of B over the (64 * nT)
columns, exactly. A is row-major `M × (64 * nT)` at `pA`, B row-major `N × (64 * nT)` at `pB`. -/
def CvalG (M₀ : Mem 𝕜) (pA pB R Cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => bfR M₀ (pA + 2 * ((64 * nT) * R + k)) * bfR M₀ (pB + 2 * ((64 * nT) * Cc + k))).sum

variable (hF : LaunchG Lg pA pB pC)
include hF

omit hF in
theorem cx_eq (c : Fin Lg.nctaid.size) : aOf Lg c 0 = (Lg.nctaid.pos c.val).x := rfl
omit hF in

theorem cy_eq (c : Fin Lg.nctaid.size) : aOf Lg c 1 = (Lg.nctaid.pos c.val).y := rfl
omit hF in

theorem cz_eq (c : Fin Lg.nctaid.size) : aOf Lg c 7 = (Lg.nctaid.pos c.val).z := rfl

theorem aBase_eq (c : Fin Lg.nctaid.size) :
    aBase (aOf Lg c) = pA + (8192 * nT) * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).x) := by
  have h4 := eval_a4 hF c
  simp only [Sol.Tc.Poly.eval_atom] at h4
  have hx := cx_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [aBase, baseAP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, eval_mP hF c, hz, hx]
  have e : ∀ z : Int, ∀ n : Nat, z = n → z.toNat = n := by omega
  apply e
  push_cast
  linear_combination h4

theorem bBase_eq (c : Fin Lg.nctaid.size) :
    bBase (aOf Lg c) = pB + (8192 * nT) * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).y) := by
  have h5 := eval_a5 hF c
  simp only [Sol.Tc.Poly.eval_atom] at h5
  have hy := cy_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [bBase, baseBP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, eval_nP hF c, hz, hy]
  have e : ∀ z : Int, ∀ n : Nat, z = n → z.toNat = n := by omega
  apply e
  push_cast
  linear_combination h5

/-- The CTA's product is C's element at its tile's row and column, in its batch: A's and B's batches
are stacked, `64 m` and `64 n` rows each. -/
theorem CvalT_eq (c : Fin Lg.nctaid.size) (r cc : Nat) :
    CvalT Lg M₀ c r cc = CvalG M₀ pA pB (64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r))
      (64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc)) := by
  simp only [CvalT, CvalG, Aval, Bval, aBase_eq hF, bBase_eq hF]
  congr 1
  apply List.map_congr_left
  intro k _
  congr 2 <;> ring

/-- The C cell of CTA `c` at tile row `r`, column `cc`. -/
abbrev cAddr (Lg : Launch 𝕜) (pC : Nat) (c : Fin Lg.nctaid.size) (r cc : Nat) : Nat :=
  pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r)) +
    (64 * (Lg.nctaid.pos c.val).y + cc))

/-- `outP r cc` at CTA `c`: C's cell at row `64 m cz + 64 cx + r`, column `64 cy + cc`. -/
theorem outP_eval (c : Fin Lg.nctaid.size) (r cc : Nat) :
    eval (aOf Lg c) (outP r cc) = (cAddr Lg pC c r cc : ℤ) := by
  have h6 := eval_a6 hF c
  have hn := eval_nP hF c
  have hm := eval_mP hF c
  simp only [Sol.Tc.Poly.eval_atom] at h6
  have hx := cx_eq (Lg := Lg) c
  have hy := cy_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [outP, cAddr, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_const, hn, hm]
  push_cast
  linear_combination h6 + 8192 * (Lg.nctaid.y : ℤ) * hx + 128 * hy +
    8192 * (Lg.nctaid.x : ℤ) * (Lg.nctaid.y : ℤ) * hz

omit hF in
theorem eval_of_sub_nil {a : Nat → Int} {p q : Sol.Tc.Poly.Poly} (h : sub p q = []) : eval a p = eval a q := by
  have := congrArg (eval a) h
  rw [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_nil] at this
  omega

omit hF in
theorem split_eq {N A B R C : Nat} (hB : B < N) (hC : C < N) (h : N * A + B = N * R + C) : A = R ∧ B = C := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· / N) h
  have h2 := congrArg (· % N) h
  simp only [Nat.mul_add_div hN, Nat.div_eq_of_lt hB, Nat.div_eq_of_lt hC, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hC, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

end

end Sol.Tc.GemmOutG
