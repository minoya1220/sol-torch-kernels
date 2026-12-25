import Sol.Tc.GemmErrBase
import Sol.Tc.GemmOutG

/-! # The GEMM within a float tolerance

`Sol.Tc.GemmOutG.gemm_correct` gives C exactly in TensorLean's semantics, where every float
operation is exact. Here each output write's value is taken as the hardware computes it
(`SymTerm.hwVal`, TensorLean's error analysis): each `mma` by MMA-Sim's model of the tensor core
(`Unspecified.TensorCoreModel`), each `add.f32` and the `cvt` to bf16 rounded to nearest. The
written bf16 pair is within `tolC` of the exact elements of C (`gemm_tol`). -/

namespace Sol.Tc.GemmErrG
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG Sol.Tc.GemmFragG
open Sol.Tc.GemmGridG Sol.Tc.GemmOutG
open Sol.Tc.Poly (InB)
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- An `mma` output element's 16 products, as pairs: row `RA + r` of the CTA's A tile against row
`RB + cc + 8 bo` of its B tile, over the 16 columns of its k-chunk. -/
theorem prods_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {j : Nat} (hj : j < 4) :
    (List.range 16).map (fun k => (fragA L M₀ c i s n (laneA (MmaShape.cAt (i.val % 32) j).1 k) (idxA (MmaShape.cAt (i.val % 32) j).1 k),
      fragB L M₀ c i s n (laneB k (MmaShape.cAt (i.val % 32) j).2) (idxB k (MmaShape.cAt (i.val % 32) j).2))) =
    (List.range 16).map fun k =>
      (Aval M₀ (aBase (aOf L c)) (RAf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1) (16 * chunk s n + k),
       Bval M₀ (bBase (aOf L c)) (RBf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boF s n) (16 * chunk s n + k)) := by
  obtain ⟨sa, na, sb, nb, bo, hk, hbo, hA, hB, hia, hib, hla, hlb, hw⟩ := op_info hl
  have hw4 : i.val / 32 < 4 := by omega
  obtain ⟨a2, a3, b2, b3⟩ := hw (i.val / 32) hw4
  have hks : keysOf s n = some ((sa, na), (sb, nb), bo) := by simp [keysOf, hl, hk]
  simp only [RAf, RBf, boF, hks]
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  apply List.map_congr_left
  intro k hk'
  have hk16 : k < 16 := List.mem_range.mp hk'
  generalize hR : (MmaShape.cAt (i.val % 32) j).1 = r at hr ⊢
  generalize hC : (MmaShape.cAt (i.val % 32) j).2 = cc at hc8 ⊢
  obtain ⟨la, ia, ra, ca, ua⟩ := a_arith r hr k hk16
  obtain ⟨lb, ib, rb, cb, ub⟩ := b_arith bo hbo cc hc8 k hk16
  rw [fragA_eq L M₀ c ha i hl hA la ia, fragB_eq L M₀ c ha i hl hbo hB lb ib]
  rw [show i.val / 32 * 32 = (i.val / 32) * 32 from rfl, row_at (aOf L c) hla hw4 ua, row_at (aOf L c) hlb hw4 ub,
    hia, hib, rowAddr_eq (aOf L c) hla (by omega), rowAddr_eq (aOf L c) hlb (by omega), hia, hib]
  simp only [if_true, Bool.false_eq_true, if_false]
  simp only [Aval, Bval]
  have hch : 16 * chunk s n < 256 := by rw [← a3]; exact Nat.mod_lt _ (by omega)
  generalize (rowLoc (ldI sa na) (32 * (i.val / 32))).2 = oa at a2 a3 ⊢
  generalize (rowLoc (ldI sb nb) (32 * (i.val / 32))).2 = ob at b2 b3 ⊢
  generalize aBase (aOf L c) = a0
  generalize bBase (aOf L c) = b0
  generalize chunk s n = ch at hch a3 b3 ⊢
  rw [show a0 + oa +
      2 * (256 * roA (8 * (idxA r k / 2) + laneA r k / 4) + coA (8 * (idxA r k / 2) + laneA r k / 4)) +
      2 * (2 * (laneA r k % 4) + idxA r k % 2) = a0 + 2 * (256 * (oa / 2 / 256 + r) + (16 * ch + k)) by rw [ra]; omega]
  rw [show b0 + ob +
      2 * (256 * roB (8 * (bo + idxB k cc / 2) + laneB k cc / 4) + coB (8 * (bo + idxB k cc / 2) + laneB k cc / 4)) +
      2 * (2 * (laneB k cc % 4) + idxB k cc % 2) = b0 + 2 * (256 * (ob / 2 / 256 + cc + 8 * bo) + (16 * ch + k)) by
    rw [rb]; omega]


/-! ## The hardware's valuation -/

section
variable (U : Unspecified 𝕜) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

/-- An `mma` output element's products, as the tensor core takes them: A's and B's fragment
elements, pair by pair. -/
def mmaPr (i : Fin 128) (s n j : Nat) : List (𝕜 × 𝕜) :=
  (List.range 16).map fun k => (fragA L M₀ c i s n (laneA (MmaShape.cAt (i.val % 32) j).1 k) (idxA (MmaShape.cAt (i.val % 32) j).1 k),
    fragB L M₀ c i s n (laneB k (MmaShape.cAt (i.val % 32) j).2) (idxB k (MmaShape.cAt (i.val % 32) j).2))

/-- The main loop's valuation on the hardware: each `mma` product, the tensor core's accumulation
(`unspecified.mma`) of its products and the zero accumulator, fit to f32, as `SymTerm.hwVal` values
an `mma`; everything else as the semantics has it. -/
def envPH (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 6 then (FP.fit .f32 {} ((U.mma .bf16 0 (mmaPr L M₀ c i s (p / 256) (p / 16 % 16)) : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
    else E1 L M₀ c i v
  | _ => E1 L M₀ c i v

/-- The value thread `i` stores at epilogue site `s`, on the hardware. -/
def stwH (i : Fin 128) (s : Nat) : Option (Val 𝕜) :=
  (stwL.lookup s).bind fun x => x.2.hwVal U (envPH U L M₀ c i) M₀

/-- `stwH` by a thread number. -/
def stwHn (o s : Nat) : Option (Val 𝕜) := if h : o < 128 then stwH U L M₀ c ⟨o, h⟩ s else none

/-- The valuation of the output writes on the hardware: each epilogue load element, the hardware's
value of the stored half it reads; everything else the semantics'. -/
def envH (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p m =>
    if p = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757 then
      (stwHn U L M₀ c (wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 / 16 % 128)
        (711 + wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 % 16)).bind
        (Val.partAt 1 ((ldA i.val s + 4 * (m - 2)) % 8 / 4))
    else envV L M₀ c i v
  | _ => envV L M₀ c i v

/-- The magnitudes of one k-chunk's products: row `r` of the CTA's A tile against row `cc` of its B
tile. -/
def Sch (r cc ch : Nat) : 𝕜 :=
  ((List.range 16).map fun k => |Aval M₀ (aBase (aOf L c)) r (16 * ch + k) * Bval M₀ (bBase (aOf L c)) cc (16 * ch + k)|).sum

/-- The magnitudes of all 256 products of row `r` of A's tile against row `cc` of B's. -/
def Stile (r cc : Nat) : 𝕜 :=
  ((List.range 256).map fun k => |Aval M₀ (aBase (aOf L c)) r k * Bval M₀ (bBase (aOf L c)) cc k|).sum

end

/-! ## Checks on the epilogue's terms -/

/-- Every stored pair is two add trees with 16 nodes and height at most 16. -/
def treesOK : Bool := stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => addTreeH T0 && addTreeH T1 && nodes T0 == 16 && nodes T1 == 16 &&
      decide (height T0 ≤ 16) && decide (height T1 ≤ 16)
  | _ => false

set_option maxRecDepth 100000 in
theorem treesOK_ok : treesOK = true := by decide +kernel

/-- The output half's `cvt`: to bf16, to nearest, no modifiers. -/
def cvtT (s m : Nat) : SymTerm :=
  .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m))

/-- Every output write's value is the pack of two such `cvt`s. -/
def cvtOK : Bool := wrLitG.all fun (_, v) => match valVars v with
  | some ((s1, m1), (s2, m2)) => symTermEq v (.app2 (.pack .b32) (cvtT s1 m1) (cvtT s2 m2))
  | none => false

set_option maxRecDepth 100000 in
theorem cvtOK_ok : cvtOK = true := by decide +kernel

/-! ## One `mma` output element -/

/-- An `mma` element on the hardware, with a zero accumulator and elements at most `amax`
(`amax ≤ 2^40`): within `rhoM` of its products' magnitudes and `tauM` of their exact sum. -/
theorem mma_leaf2 (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (Pr : List (𝕜 × 𝕜)) (hlen : Pr.length = 16)
    (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ)) (hA : ∀ p ∈ Pr, |p.1| ≤ amax) (hB : ∀ p ∈ Pr, |p.2| ≤ amax)
    (hS : (Pr.map fun p => |p.1 * p.2|).sum ≤ 2 ^ (100 : ℕ)) :
    ∃ r : 𝕜, FP.fit .f32 {} ((U.mma .bf16 0 Pr : 𝕜) : ExtReal 𝕜) = some (r : ExtReal 𝕜) ∧
      |r - (Pr.map fun p => p.1 * p.2).sum| ≤ rhoM * (Pr.map fun p => |p.1 * p.2|).sum + tauM amax := by
  apply mma_leaf U htc Pr hlen amax hA hB
  have hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ padM amax := by
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.bf16.emin * (amax + amax) := by positivity
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.bf16.emin * 2 ^ FloatFormat.bf16.emin := by positivity
    simp only [padM]; linarith
  have hpadP : 2 ^ FTy.bf16.fmt.emin * (amax + amax) + 2 ^ FTy.bf16.fmt.emin * 2 ^ FTy.bf16.fmt.emin ≤ padM amax := by
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.fp32.emin := by positivity
    simp only [padM, FTy.fmt]; linarith
  have hdot := abs_fusedDotAdd_sub_le 25 .bf16 (0 : 𝕜) Pr amax amax (padM amax) hA hB hpadC hpadP
  rw [hlen] at hdot
  simp only [zero_add, abs_zero] at hdot
  have hsum := abs_sum_map_le Pr (fun p => p.1 * p.2)
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have ht1 := tauM_le ham0 ham
  have hfe : (0 : 𝕜) ≤ ((Dy.flushEta FloatFormat.fp32 false).toField : 𝕜) := by
    rw [Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have hS0 : 0 ≤ (Pr.map fun p => |p.1 * p.2|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hrs : rhoM * (Pr.map fun p => |p.1 * p.2|).sum ≤ (Pr.map fun p => |p.1 * p.2|).sum := by
    have := mul_le_mul_of_nonneg_right hr1 hS0; linarith
  have hfd : |fusedDotAdd 25 .bf16 (0 : 𝕜) Pr| ≤ |fusedDotAdd 25 .bf16 (0 : 𝕜) Pr - (Pr.map fun p => p.1 * p.2).sum| +
      |(Pr.map fun p => p.1 * p.2).sum| := by
    have := abs_add_le (fusedDotAdd 25 .bf16 (0 : 𝕜) Pr - (Pr.map fun p => p.1 * p.2).sum) (Pr.map fun p => p.1 * p.2).sum
    simpa using this
  simp only [rhoM, tauM] at hrs ht1
  push_cast at hdot hrs ht1
  have h2 : (2 : 𝕜) ^ (100 : ℕ) * 3 + 1 ≤ 2 ^ (127 : ℕ) := by norm_num
  linarith

/-- A product leaf of writer `o`'s tree on the hardware: its `mma` element, within `rhoM` of its
k-chunk's magnitudes and `tauM` of the exact product. -/
theorem leaf_hw (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (o : Fin 128) {v : Var} {r cc ch : Nat} (h : leafRC o.val v = some (r, cc, ch)) (hr : r < 64) (hcc : cc < 64) :
    ∃ x : 𝕜, envPH U L M₀ c o v = some (.num .fp32 (x : ExtReal 𝕜)) ∧
      |x - prodF L M₀ c o v| ≤ rhoM * Sch L M₀ c r cc ch + tauM amax := by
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
      have hch : chunk s (p / 256) < 16 := by simp only [chunk]; split_ifs <;> omega
      have hPr := prods_eq L M₀ c ha o hl hj
      rw [MmaShape.cAt_spec _ (by omega) _ hj] at hPr
      have hPr' : mmaPr L M₀ c o s (p / 256) (p / 16 % 16) = (List.range 16).map fun k =>
          (Aval M₀ (aBase (aOf L c)) (RAf s (p / 256) (o.val / 32) + (o.val % 32 / 4 + 8 * (p / 16 % 16 / 2))) (16 * chunk s (p / 256) + k),
           Bval M₀ (bBase (aOf L c)) (RBf s (p / 256) (o.val / 32) + (2 * (o.val % 32 % 4) + p / 16 % 16 % 2) + 8 * boF s (p / 256))
             (16 * chunk s (p / 256) + k)) := by
        simp only [mmaPr, MmaShape.cAt_spec _ (by omega) _ hj]; exact hPr
      set Pr := mmaPr L M₀ c o s (p / 256) (p / 16 % 16) with hPrdef
      have hlen : Pr.length = 16 := by rw [hPr']; simp
      have hA : ∀ q ∈ Pr, |q.1| ≤ amax := by
        intro q hq; rw [hPr'] at hq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        exact hAel _ _ hr (by have := List.mem_range.mp hk; omega)
      have hB : ∀ q ∈ Pr, |q.2| ≤ amax := by
        intro q hq; rw [hPr'] at hq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        exact hBel _ _ hcc (by have := List.mem_range.mp hk; omega)
      have hSv : (Pr.map fun q => |q.1 * q.2|).sum = Sch L M₀ c
          (RAf s (p / 256) (o.val / 32) + (o.val % 32 / 4 + 8 * (p / 16 % 16 / 2)))
          (RBf s (p / 256) (o.val / 32) + (2 * (o.val % 32 % 4) + p / 16 % 16 % 2) + 8 * boF s (p / 256))
          (chunk s (p / 256)) := by
        rw [hPr']; simp only [Sch, List.map_map, Function.comp_def]
      have hS : (Pr.map fun q => |q.1 * q.2|).sum ≤ 2 ^ (100 : ℕ) := by
        have hle : ∀ x ∈ Pr.map (fun q => |q.1 * q.2|), x ≤ amax * amax := by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          rw [abs_mul]
          exact mul_le_mul (hA q hq) (hB q hq) (abs_nonneg _) ham0
        have := List.sum_le_length_nsmul _ _ hle
        simp only [List.length_map, hlen, nsmul_eq_mul] at this
        have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
        have h3 : (16 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (100 : ℕ) := by norm_num
        push_cast at this
        nlinarith
      obtain ⟨x, hx, hxe⟩ := mma_leaf2 U htc Pr hlen amax ham0 ham hA hB hS
      refine ⟨x, ?_, ?_⟩
      · simp only [envPH, h6, ↓reduceIte, ← hPrdef, hx, Option.map_some]
      · have hpf : prodF L M₀ c o (.warpValue s p 0) = (Pr.map fun q => q.1 * q.2).sum := by
          simp only [prodF, Sol.Tc.mmaAcc]
          rw [fragC_eq L M₀ c o hl hj, foldl_add_sum (f := fun k =>
            fragA L M₀ c o s (p / 256) (laneA (MmaShape.cAt (o.val % 32) (p / 16 % 16)).1 k)
              (idxA (MmaShape.cAt (o.val % 32) (p / 16 % 16)).1 k) *
            fragB L M₀ c o s (p / 256) (laneB k (MmaShape.cAt (o.val % 32) (p / 16 % 16)).2)
              (idxB k (MmaShape.cAt (o.val % 32) (p / 16 % 16)).2)), zero_add]
          simp only [hPrdef, mmaPr, List.map_map, Function.comp_def]
        rw [hpf, ← hSv]
        exact hxe
  | _ => simp [leafRC] at h

/-! ## One output column's add tree -/

/-- The add tree's error bound: `(1+u)^16` of the 16 `mma` errors, `(1+u)^16 - 1` of the products'
magnitudes `S`, and 16 roundings near zero. -/
def Etree (amax S : 𝕜) : 𝕜 :=
  (1 + u32) ^ 16 * (rhoM * S + 16 * tauM amax) + ((1 + u32) ^ 16 - 1) * S + 16 * (1 + u32) ^ 16 * e32

theorem Stile_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r cc : Nat) :
    Stile L M₀ c r cc = ((List.range 16).map (Sch L M₀ c r cc)).sum := by
  rw [Stile, range256, List.map_flatMap, sum_flatMap']
  congr 1

theorem Stile_le (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (amax : 𝕜) (ham0 : 0 ≤ amax)
    (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {r cc : Nat} (hr : r < 64) (hcc : cc < 64) :
    0 ≤ Stile L M₀ c r cc ∧ Stile L M₀ c r cc ≤ 2 ^ (88 : ℕ) := by
  constructor
  · exact List.sum_nonneg (fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hle : ∀ x ∈ (List.range 256).map (fun k => |Aval M₀ (aBase (aOf L c)) r k * Bval M₀ (bBase (aOf L c)) cc k|),
      x ≤ amax * amax := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [abs_mul]
    exact mul_le_mul (hAel r k hr (List.mem_range.mp hk)) (hBel cc k hcc (List.mem_range.mp hk)) (abs_nonneg _) ham0
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
  have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
  have h3 : (256 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (88 : ℕ) := by norm_num
  push_cast at this
  simp only [Stile]
  nlinarith

theorem sum_map_const' {α : Type} (l : List α) (a : 𝕜) : (l.map fun _ => a).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- One output column's add tree on the hardware: within `Etree` of the column's exact sum. -/
theorem cell_hw (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {t s m r cc : Nat} (hcell : cellOK t s m r cc = true) (hr : r < 64) (hcc : cc < 64)
    {o : Nat} {T : SymTerm} (hsrc : srcTree t s m = some (o, T)) (ho : o < 128)
    (hT : addTreeH T = true ∧ nodes T = 16 ∧ height T ≤ 16) :
    ∃ h : 𝕜, T.hwVal U (envPH U L M₀ c ⟨o, ho⟩) M₀ = some (.num .fp32 (h : ExtReal 𝕜)) ∧
      |h - CvalT L M₀ c r cc| ≤ Etree amax (Stile L M₀ c r cc) := by
  have hsum := cell_sum L M₀ c ha hcell hsrc ho
  have hc' := hcell
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := hc'
  let chf : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let fH : Var → 𝕜 := fun v => realOf ((envPH U L M₀ c ⟨o, ho⟩ v).bind (FP.ofVal .fp32))
  obtain ⟨τ, hτ⟩ : ∃ τ : 𝕜, τ = tauM amax := ⟨_, rfl⟩
  let δ : Var → 𝕜 := fun v => rhoM * Sch L M₀ c r cc (chf v) + τ
  have hrc : ∀ v ∈ leaves T, ∃ ch, leafRC o v = some (r, cc, ch) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨c', rfl⟩
  have hleaf : ∀ v ∈ leaves T, envPH U L M₀ c ⟨o, ho⟩ v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧
      |fH v - prodF L M₀ c ⟨o, ho⟩ v| ≤ δ v := by
    intro v hv
    obtain ⟨ch, hch⟩ := hrc v hv
    obtain ⟨x, hx, hxe⟩ := leaf_hw U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ hch hr hcc
    have hfx : fH v = x := by simp [fH, hx, realOf, FP.ofVal]
    refine ⟨by rw [hfx]; exact hx, ?_⟩
    rw [hfx]
    simpa [δ, chf, hch, hτ] using hxe
  have habs : ∀ v ∈ leaves T, |prodF L M₀ c ⟨o, ho⟩ v| ≤ Sch L M₀ c r cc (chf v) := by
    intro v hv
    obtain ⟨ch, hch⟩ := hrc v hv
    rw [leaf_prod L M₀ c ha ⟨o, ho⟩ hch]
    simp only [chf, hch, Option.map_some, Option.getD_some, Sch]
    exact abs_sum_map_le _ _
  have hperm : ((leaves T).map chf).Perm (List.range 16) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [chf] using hcnt c' (List.mem_range.mpr hc'))
  have hSsum : ((leaves T).map fun v => Sch L M₀ c r cc (chf v)).sum = Stile L M₀ c r cc := by
    rw [Stile_eq, show (fun v => Sch L M₀ c r cc (chf v)) = Sch L M₀ c r cc ∘ chf from rfl, ← List.map_map,
      (hperm.map _).sum_eq]
  have hδsum : ((leaves T).map δ).sum = rhoM * Stile L M₀ c r cc + 16 * τ := by
    simp only [δ, List.sum_map_add, sum_map_const']
    rw [← hSsum, List.sum_map_mul_left, (by simpa using hlen : (leaves T).length = 16)]
    norm_num
  have hMle : ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum ≤ Stile L M₀ c r cc := by
    rw [← hSsum]; exact List.sum_le_sum habs
  have hM0 : 0 ≤ ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  obtain ⟨hS0, hS1⟩ := Stile_le L M₀ c amax ham0 ham hAel hBel hr hcc
  have hq1 : (1 : 𝕜) ≤ (1 + u32) ^ 16 := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
  have hq2 := q_le (𝕜 := 𝕜)
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 : τ ≤ 1 := hτ ▸ tauM_le ham0 ham
  have ht0 : (0 : 𝕜) ≤ τ := by
    rw [hτ]; simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hov : (1 + u32) ^ 16 * (((leaves T).map δ).sum + ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum)
      + nodes T * (1 + u32) ^ 16 * e32 ≤ FloatFormat.fp32.maxFinite := by
    rw [hδsum, hT.2.1]
    generalize Stile L M₀ c r cc = S at *
    generalize ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum = Mx at *
    generalize (1 + u32 : 𝕜) ^ 16 = q at *
    generalize (rhoM : 𝕜) = ρ at *
    generalize (e32 : 𝕜) = e at *
    generalize (FloatFormat.fp32.maxFinite : 𝕜) = mf at *
    have hrS : ρ * S ≤ S := by nlinarith
    have h0 : 0 ≤ ρ * S + 16 * τ + Mx := by positivity
    have hX : q * (ρ * S + 16 * τ + Mx) ≤ 2 * (ρ * S + 16 * τ + Mx) := mul_le_mul_of_nonneg_right hq2 h0
    have hY : q * e ≤ 2 * 1 := mul_le_mul hq2 he1 he0 (by norm_num)
    have h4 : 2 * (2 * (2 : 𝕜) ^ (88 : ℕ) + 16) + 32 ≤ 2 ^ (127 : ℕ) := by norm_num
    push_cast
    nlinarith
  obtain ⟨w, h, hw, hof, herr, hnum⟩ := tree_hw U 16 T hT.1 hT.2.2 hleaf hov
  refine ⟨h, by rw [hw, hnum (by rw [hT.2.1]; norm_num)], ?_⟩
  rw [hsum, hδsum, hT.2.1, hτ] at herr
  have hq0 : (0 : 𝕜) ≤ (1 + u32) ^ 16 - 1 := by linarith
  have hMq := mul_le_mul_of_nonneg_left hMle hq0
  simp only [Etree]
  push_cast at herr
  generalize Stile L M₀ c r cc = S at *
  generalize ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum = Mx at *
  generalize (1 + u32 : 𝕜) ^ 16 = q at *
  linarith

/-! ## Every stored tree on the hardware -/

/-- Every leaf of every stored tree, for every writer, names rows inside the tiles, and each tree has
16 leaves. -/
def leafRowsOK : Bool := (List.range 128).all fun o => stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => (leaves T0).length == 16 && (leaves T1).length == 16 &&
      (leaves T0 ++ leaves T1).all fun v => match leafRC o v with
        | some (ra, rb, _) => decide (ra < 64) && decide (rb < 64)
        | none => false
  | _ => false

set_option maxRecDepth 100000 in
theorem leafRowsOK_ok : leafRowsOK = true := by decide +kernel

theorem leaf_ch {o : Nat} {v : Var} {ra rb ch : Nat} (h : leafRC o v = some (ra, rb, ch)) : ch < 16 := by
  cases v with
  | warpValue s p m =>
    cases m with
    | succ m => simp [leafRC] at h
    | zero =>
      simp only [leafRC] at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; simp only [chunk]; split_ifs <;> omega
  | _ => simp [leafRC] at h

theorem Sch_le (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (amax : 𝕜) (ham0 : 0 ≤ amax)
    (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {r cc ch : Nat} (hr : r < 64) (hcc : cc < 64) (hch : ch < 16) :
    0 ≤ Sch L M₀ c r cc ch ∧ Sch L M₀ c r cc ch ≤ 2 ^ (84 : ℕ) := by
  constructor
  · exact List.sum_nonneg (fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hle : ∀ x ∈ (List.range 16).map (fun k => |Aval M₀ (aBase (aOf L c)) r (16 * ch + k) *
      Bval M₀ (bBase (aOf L c)) cc (16 * ch + k)|), x ≤ amax * amax := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hk
    rw [abs_mul]
    exact mul_le_mul (hAel r _ hr (by omega)) (hBel cc _ hcc (by omega)) (abs_nonneg _) ham0
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
  have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
  have h3 : (16 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (84 : ℕ) := by norm_num
  push_cast at this
  simp only [Sch]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- A stored tree on the hardware has an f32 value. -/
theorem tree_ex (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (o : Fin 128) {T : SymTerm} (hT : addTreeH T = true ∧ nodes T = 16 ∧ height T ≤ 16)
    (hlen : (leaves T).length = 16)
    (hlv : ∀ v ∈ leaves T, ∃ ra rb ch, leafRC o.val v = some (ra, rb, ch) ∧ ra < 64 ∧ rb < 64) :
    ∃ h : 𝕜, T.hwVal U (envPH U L M₀ c o) M₀ = some (.num .fp32 (h : ExtReal 𝕜)) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : 𝕜, τ = tauM amax := ⟨_, rfl⟩
  let SchV : Var → 𝕜 := fun v => match leafRC o.val v with
    | some (ra, rb, ch) => Sch L M₀ c ra rb ch
    | none => 0
  let fH : Var → 𝕜 := fun v => realOf ((envPH U L M₀ c o v).bind (FP.ofVal .fp32))
  let δ : Var → 𝕜 := fun v => rhoM * SchV v + τ
  have hleaf : ∀ v ∈ leaves T, envPH U L M₀ c o v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧
      |fH v - prodF L M₀ c o v| ≤ δ v := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    obtain ⟨x, hx, hxe⟩ := leaf_hw U htc L M₀ c ha amax ham0 ham hAel hBel o hch hra hrb
    have hfx : fH v = x := by simp [fH, hx, realOf, FP.ofVal]
    refine ⟨by rw [hfx]; exact hx, ?_⟩
    rw [hfx]
    simpa [δ, SchV, hch, hτ] using hxe
  have hS : ∀ v ∈ leaves T, 0 ≤ SchV v ∧ SchV v ≤ 2 ^ (84 : ℕ) := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    simpa [SchV, hch] using Sch_le L M₀ c amax ham0 ham hAel hBel hra hrb (leaf_ch hch)
  have habs : ∀ v ∈ leaves T, |prodF L M₀ c o v| ≤ 2 ^ (84 : ℕ) := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    rw [leaf_prod L M₀ c ha o hch]
    exact (abs_sum_map_le _ _).trans (Sch_le L M₀ c amax ham0 ham hAel hBel hra hrb (leaf_ch hch)).2
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 : τ ≤ 1 := hτ ▸ tauM_le ham0 ham
  have hδle : ∀ x ∈ (leaves T).map δ, x ≤ 2 ^ (84 : ℕ) + 1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, h1⟩ := hS v hv
    have : rhoM * SchV v ≤ SchV v := by nlinarith
    simp only [δ]; linarith
  have hMle : ∀ x ∈ (leaves T).map (fun v => |prodF L M₀ c o v|), x ≤ 2 ^ (84 : ℕ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact habs v hv
  have hΔ := List.sum_le_length_nsmul _ _ hδle
  have hM := List.sum_le_length_nsmul _ _ hMle
  simp only [List.length_map, hlen, nsmul_eq_mul] at hΔ hM
  have hΔ0 : 0 ≤ ((leaves T).map δ).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, -⟩ := hS v hv
    have ht0 : (0 : 𝕜) ≤ τ := by
      rw [hτ]; simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
    simp only [δ]; positivity)
  have hM0 : 0 ≤ ((leaves T).map fun v => |prodF L M₀ c o v|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hq2 := q_le (𝕜 := 𝕜)
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hov : (1 + u32) ^ 16 * (((leaves T).map δ).sum + ((leaves T).map fun v => |prodF L M₀ c o v|).sum)
      + nodes T * (1 + u32) ^ 16 * e32 ≤ FloatFormat.fp32.maxFinite := by
    rw [hT.2.1]
    generalize ((leaves T).map δ).sum = Δ at *
    generalize ((leaves T).map fun v => |prodF L M₀ c o v|).sum = Mx at *
    generalize (1 + u32 : 𝕜) ^ 16 = q at *
    generalize (e32 : 𝕜) = e at *
    generalize (FloatFormat.fp32.maxFinite : 𝕜) = mf at *
    push_cast at hΔ hM ⊢
    have h0 : 0 ≤ Δ + Mx := by positivity
    have hX : q * (Δ + Mx) ≤ 2 * (Δ + Mx) := mul_le_mul_of_nonneg_right hq2 h0
    have hY : q * e ≤ 2 * 1 := mul_le_mul hq2 he1 he0 (by norm_num)
    have h4 : 2 * (16 * ((2 : 𝕜) ^ (84 : ℕ) + 1) + 16 * 2 ^ (84 : ℕ)) + 32 ≤ 2 ^ (127 : ℕ) := by norm_num
    nlinarith
  obtain ⟨w, h, hw, -, -, hnum⟩ := tree_hw U 16 T hT.1 hT.2.2 hleaf hov
  exact ⟨h, by rw [hw, hnum (by rw [hT.2.1]; norm_num)]⟩

/-! ## One output half -/

/-- The tolerance of one output half: the bf16 rounding of a value within `Etree` of `C`. -/
def tolT (amax S C : 𝕜) : 𝕜 := u16 * (|C| + Etree amax S) + e16 + Etree amax S

theorem Etree_le {amax S : 𝕜} (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ)) (hS0 : 0 ≤ S) :
    0 ≤ Etree amax S ∧ Etree amax S ≤ 3 * S + 64 := by
  have hq1 : (1 : 𝕜) ≤ (1 + u32) ^ 16 := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
  have hq2 := q_le (𝕜 := 𝕜)
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 := tauM_le ham0 ham
  have ht0 : (0 : 𝕜) ≤ tauM amax := by
    simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  simp only [Etree]
  generalize (1 + u32 : 𝕜) ^ 16 = q at *
  generalize (rhoM : 𝕜) = ρ at *
  generalize tauM amax = τ at *
  generalize (e32 : 𝕜) = e at *
  constructor
  · have : 0 ≤ q - 1 := by linarith
    positivity
  · have h1 : q * (ρ * S + 16 * τ) ≤ 2 * (S + 16) := by
      have : ρ * S + 16 * τ ≤ S + 16 := by nlinarith
      have h0 : 0 ≤ ρ * S + 16 * τ := by positivity
      calc q * (ρ * S + 16 * τ) ≤ 2 * (ρ * S + 16 * τ) := mul_le_mul_of_nonneg_right hq2 h0
        _ ≤ _ := by linarith
    have h2 : (q - 1) * S ≤ 1 * S := mul_le_mul_of_nonneg_right (by linarith) hS0
    have h3 : 16 * q * e ≤ 32 := by nlinarith
    linarith

set_option maxHeartbeats 1000000 in
/-- One output half on the hardware: the bf16 of the column's add tree, within `tolT` of `C`. -/
theorem hw_half (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (i : Fin 128) {s m r cc : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6)
    (hc : cellOK i.val s m r cc = true) (hr : r < 64) (hcc : cc < 64) :
    ∃ hb : 𝕜, (cvtT s m).hwVal U (envH U L M₀ c i) M₀ = some (.num .bf16 (hb : ExtReal 𝕜)) ∧
      |hb - CvalT L M₀ c r cc| ≤ tolT amax (Stile L M₀ c r cc) (CvalT L M₀ c r cc) := by
  rcases hsrc : srcTree i.val s m with _ | ⟨o, T⟩
  · simp [cellOK, hsrc] at hc
  have ho := srcTree_o hsrc
  have hx : 4 * (s - 749) + (m - 2) < 32 := by omega
  have hsrc' := hsrc
  unfold srcTree at hsrc'
  simp only [wrT2_get i.isLt hx] at hsrc'
  generalize he : wrT.getD (32 * i.val + (4 * (s - 749) + (m - 2))) 0 = e at hsrc'
  have he' : wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 = e := by rw [← he, Nat.add_assoc]
  split at hsrc'
  · rename_i A T0 T1 hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hsrc'
    obtain ⟨hoe, hT⟩ := hsrc'
    have hok := List.all_eq_true.mp treesOK_ok _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨ht0, ht1⟩, hn0⟩, hn1⟩, hh0⟩, hh1⟩ := hok
    have hrw := List.all_eq_true.mp (List.all_eq_true.mp leafRowsOK_ok o (List.mem_range.mpr ho)) _
      (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_append] at hrw
    obtain ⟨⟨hl0, hl1⟩, hlv⟩ := hrw
    have hlv' : ∀ v, v ∈ leaves T0 ∨ v ∈ leaves T1 → ∃ ra rb ch, leafRC o v = some (ra, rb, ch) ∧ ra < 64 ∧ rb < 64 := by
      intro v hv
      have := hlv v hv
      rcases hrc : leafRC o v with _ | ⟨ra, rb, ch⟩
      · rw [hrc] at this; cases this
      rw [hrc] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨ra, rb, ch, rfl, this.1, this.2⟩
    obtain ⟨x0, hx0⟩ := tree_ex U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ ⟨ht0, hn0, hh0⟩ hl0
      (fun v hv => hlv' v (.inl hv))
    obtain ⟨x1, hx1⟩ := tree_ex U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ ⟨ht1, hn1, hh1⟩ hl1
      (fun v hv => hlv' v (.inr hv))
    have hTs : addTreeH T = true ∧ nodes T = 16 ∧ height T ≤ 16 := by
      rw [← hT]; split
      · exact ⟨ht0, hn0, hh0⟩
      · exact ⟨ht1, hn1, hh1⟩
    obtain ⟨xC, hxC, herr⟩ := cell_hw U htc L M₀ c ha amax ham0 ham hAel hBel hc hr hcc hsrc ho hTs
    have hpair : stwHn U L M₀ c o (711 + e % 16) = some (.pair (.num .fp32 (x0 : ExtReal 𝕜)) (.num .fp32 (x1 : ExtReal 𝕜))) := by
      simp only [stwHn, ho, ↓reduceDIte, stwH, hl, Option.bind_some, SymTerm.hwVal, hx0, hx1, Option.bind_eq_bind]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval]
      exact pack_num _ _ _ _ _
    have henv : envH U L M₀ c i (.warpValue s 2 m) = some (.num .fp32 (xC : ExtReal 𝕜)) := by
      simp only [envH, show (2 = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757) by omega, ↓reduceIte, he', hoe, hpair,
        Option.bind_some]
      have hh : (ldA i.val s + 4 * (m - 2)) % 8 / 4 < 2 := by omega
      rcases Nat.lt_or_ge ((ldA i.val s + 4 * (m - 2)) % 8 / 4) 1 with hh0 | hh1
      · have h0 : (ldA i.val s + 4 * (m - 2)) % 8 / 4 = 0 := by omega
        rw [h0] at hT ⊢
        simp only [↓reduceIte] at hT
        subst hT
        rw [hx0] at hxC
        have : x0 = xC := by simpa using hxC
        simp [Val.partAt, this]
      · have h0 : (ldA i.val s + 4 * (m - 2)) % 8 / 4 = 1 := by omega
        rw [h0] at hT ⊢
        simp only [one_ne_zero, ↓reduceIte] at hT
        subst hT
        rw [hx1] at hxC
        have : x1 = xC := by simpa using hxC
        simp [Val.partAt, this]
    obtain ⟨hS0, hS1⟩ := Stile_le L M₀ c amax ham0 ham hAel hBel hr hcc
    obtain ⟨hE0, hE1⟩ := Etree_le (S := Stile L M₀ c r cc) ham0 ham hS0
    have hCle : |CvalT L M₀ c r cc| ≤ Stile L M₀ c r cc := by
      simp only [CvalT, Stile]
      refine (abs_sum_map_le _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have hxle : |xC| ≤ |CvalT L M₀ c r cc| + Etree amax (Stile L M₀ c r cc) := by
      have := abs_sub_abs_le_abs_sub xC (CvalT L M₀ c r cc); linarith
    have hm16 := maxF16_ge (𝕜 := 𝕜)
    have hmarg : |xC| ≤ FloatFormat.bf16.maxFinite := by
      have h4 : 4 * (2 : 𝕜) ^ (88 : ℕ) + 64 ≤ 2 ^ (127 : ℕ) := by norm_num
      have h5 : (FTy.bf16.fmt.maxFinite : 𝕜) = FloatFormat.bf16.maxFinite := rfl
      linarith
    obtain ⟨hb, hhb⟩ := hwFit_some_of_abs_le (𝕜 := 𝕜) .bf16 false (z := xC) hmarg
    have hhb' : hwFit .bf16 {} ((xC : 𝕜) : ExtReal 𝕜) = some (hb : ExtReal 𝕜) := hhb
    have hberr := abs_hwFit_sub_le (𝕜 := 𝕜) .bf16 {} hhb' hmarg
    refine ⟨hb, ?_, ?_⟩
    · simp only [cvtT, SymTerm.hwVal, henv, Option.bind_eq_bind, Option.bind_some]
      exact hw_cvt U M₀ (by simp [FP.ofVal]) hhb'
    · have hb1 : |hb - xC| ≤ u16 * |xC| + e16 := hberr
      have hu16 : (0 : 𝕜) ≤ u16 := by simp only [u16, roundUnit]; positivity
      have hux : u16 * |xC| ≤ u16 * (|CvalT L M₀ c r cc| + Etree amax (Stile L M₀ c r cc)) :=
        mul_le_mul_of_nonneg_left hxle hu16
      have htri : |hb - CvalT L M₀ c r cc| ≤ |hb - xC| + |xC - CvalT L M₀ c r cc| := abs_sub_le _ _ _
      simp only [tolT]
      linarith
  · cases hsrc'

/-! ## The whole launch -/

section
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}
open Sol.Tc.GemmLaunchG Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

/-- The magnitudes of the 256 products of C's element at global row `R`, column `Cc` (the rows of the
batches stacked, as `CvalG` takes them). -/
def SG (M₀ : Mem 𝕜) (pA pB R Cc : Nat) : 𝕜 :=
  ((List.range 256).map fun k => |bfR M₀ (pA + 2 * (256 * R + k)) * bfR M₀ (pB + 2 * (256 * Cc + k))|).sum

variable (hF : LaunchG Lg pA pB pC)
include hF

theorem Stile_eqG (c : Fin Lg.nctaid.size) (r cc : Nat) :
    Stile Lg M₀ c r cc = SG M₀ pA pB (64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r))
      (64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc)) := by
  simp only [Stile, SG, Aval, Bval, aBase_eq hF, bBase_eq hF]
  congr 1
  apply List.map_congr_left
  intro k _
  congr 3 <;> omega

theorem rowA_lt (c : Fin Lg.nctaid.size) {r : Nat} (hr : r < 64) :
    64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r) < 64 * (Lg.nctaid.x * Lg.nctaid.z) := by
  obtain ⟨hx, -, hz⟩ := dim3_pos_lt c.isLt
  have : Lg.nctaid.x * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).x + 1 ≤ Lg.nctaid.x * Lg.nctaid.z := by
    calc Lg.nctaid.x * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).x + 1
        ≤ Lg.nctaid.x * (Lg.nctaid.pos c.val).z + Lg.nctaid.x := by omega
      _ = Lg.nctaid.x * ((Lg.nctaid.pos c.val).z + 1) := by ring
      _ ≤ Lg.nctaid.x * Lg.nctaid.z := Nat.mul_le_mul_left _ hz
  omega

theorem rowB_lt (c : Fin Lg.nctaid.size) {cc : Nat} (hcc : cc < 64) :
    64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc) < 64 * (Lg.nctaid.y * Lg.nctaid.z) := by
  obtain ⟨-, hy, hz⟩ := dim3_pos_lt c.isLt
  have : Lg.nctaid.y * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).y + 1 ≤ Lg.nctaid.y * Lg.nctaid.z := by
    calc Lg.nctaid.y * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).y + 1
        ≤ Lg.nctaid.y * (Lg.nctaid.pos c.val).z + Lg.nctaid.y := by omega
      _ = Lg.nctaid.y * ((Lg.nctaid.pos c.val).z + 1) := by ring
      _ ≤ Lg.nctaid.y * Lg.nctaid.z := Nat.mul_le_mul_left _ hz
  omega

theorem tileA_le (c : Fin Lg.nctaid.size) {amax : 𝕜}
    (hAg : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < 256 → |bfR M₀ (pA + 2 * (256 * R + k))| ≤ amax) :
    ∀ r k, r < 64 → k < 256 → |Aval M₀ (aBase (aOf Lg c)) r k| ≤ amax := by
  intro r k hr hk
  have h := hAg _ k (rowA_lt hF c hr) hk
  simp only [Aval, aBase_eq hF]
  convert h using 3
  omega

theorem tileB_le (c : Fin Lg.nctaid.size) {amax : 𝕜}
    (hBg : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < 256 → |bfR M₀ (pB + 2 * (256 * R + k))| ≤ amax) :
    ∀ cc k, cc < 64 → k < 256 → |Bval M₀ (bBase (aOf Lg c)) cc k| ≤ amax := by
  intro cc k hcc hk
  have h := hBg _ k (rowB_lt hF c hcc) hk
  simp only [Bval, bBase_eq hF]
  convert h using 3
  omega

omit hF in
/-- **The GEMM within a float tolerance.** For every batched launch of full 64×64 tiles (`LaunchG`),
every output write of every thread of every CTA, taken as the hardware computes it, is within
`tolT` of the exact elements of C. Each `mma` is MMA-Sim's tensor-core accumulation
(`Unspecified.TensorCoreModel`: products exact, terms truncated toward zero 25 bits below the
largest, the sum truncated to f32; an assumption about the GPU beyond the PTX ISA); each `add.f32`
and the `cvt` to bf16 round to nearest. The write at C's cell (row `R`, columns `Cc`, `Cc + 1` of
the stacked batches) holds bf16 values `h0`, `h1` with
`|h0 - CvalG R Cc| ≤ tolT amax (SG R Cc) (CvalG R Cc)`, where `SG R Cc = Σ_k |A[R][k] · B[Cc][k]|`
and `tolT ≈ 2^-8 |C| + 1.6·10^-6 · SG` (`2^-8` the bf16 output's half ulp). Hypotheses: every element
of A and B at most `amax ≤ 2^40` in magnitude. -/
theorem gemm_tol (hF : LaunchG Lg pA pB pC) (U : Unspecified 𝕜) (htc : U.TensorCoreModel) (amax : 𝕜)
    (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAg : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < 256 → |bfR M₀ (pA + 2 * (256 * R + k))| ≤ amax)
    (hBg : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < 256 → |bfR M₀ (pB + 2 * (256 * R + k))| ≤ amax)
    (c : Fin Lg.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all i)
    {a : Nat} (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ a = cAddr Lg pC c r cc ∧
      let R := 64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r)
      let Cc := 64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc)
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envH U Lg M₀ c i) M₀ = some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalG M₀ pA pB R Cc| ≤ tolT amax (SG M₀ pA pB R Cc) (CvalG M₀ pA pB R Cc) ∧
        |h1 - CvalG M₀ pA pB R (Cc + 1)| ≤ tolT amax (SG M₀ pA pB R (Cc + 1)) (CvalG M₀ pA pB R (Cc + 1)) := by
  have hA := inB_ok hF c
  have hAel := tileA_le hF c hAg
  have hBel := tileB_le hF c hBg
  obtain ⟨k, hk⟩ := hWc_ok i sw hsw
  have hmem := in_wrLit hk
  obtain ⟨-, ha, -⟩ := hr
  have hcv := List.all_eq_true.mp cvtOK_ok _ hmem
  have hp := List.all_eq_true.mp (outPart_all (i.val / 16) (by omega)) _ hmem
  simp only at hp hcv
  split at hp
  · rename_i s1 m1 s2 m2 hvv
    rw [hvv] at hcv
    simp only [symTermEq_iff] at hcv
    have ht := List.all_eq_true.mp hp i.val (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    try simp only at ht
    split at ht
    · rename_i p hpv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨⟨hsub, hr64⟩, heven⟩, hc1⟩, hc2⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
      generalize hrc : decRC p = rc at hsub hr64 heven hc1 hc2
      obtain ⟨r, cc⟩ := rc
      have hcc : cc < 64 := by
        have : cc = (decRC p).2 := by rw [hrc]
        rw [this]; simp only [decRC]; omega
      simp only at heven hr64
      rw [evalV_of (conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hpv)] at ha
      simp only [Option.some.injEq, Val.int.injEq] at ha
      rw [eval_of_sub_nil hsub, outP_eval hF c] at ha
      refine ⟨r, cc, hr64, by omega, heven, by exact_mod_cast ha.symm, ?_⟩
      obtain ⟨x0, hx0, he0⟩ := hw_half U htc Lg M₀ c hA amax ham0 ham hAel hBel i b1 b2 b3 b4 hc1 hr64 hcc
      obtain ⟨x1, hx1, he1⟩ := hw_half U htc Lg M₀ c hA amax ham0 ham hAel hBel i b5 b6 b7 b8 hc2 hr64 (by omega)
      refine ⟨x0, x1, ?_, ?_, ?_⟩
      · rw [hcv]
        simp only [SymTerm.hwVal, hx0, hx1, Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval]
        exact pack_num _ _ _ _ _
      · rw [← CvalT_eq hF, ← Stile_eqG hF]; exact he0
      · rw [show 64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc) + 1 =
            64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + (cc + 1)) by ring,
          ← CvalT_eq hF, ← Stile_eqG hF]; exact he1
    · cases ht
  · cases hp

end

end Sol.Tc.GemmErrG
