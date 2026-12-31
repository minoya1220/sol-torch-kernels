import Sol.TcAnyM.MmaDataT
import Reconstruct.Numerics.TensorCore
import Sol.Tc.MmaSm120
import Reconstruct.Numerics.Core

/-! # Rounding on the hardware: the GEMM's three kinds of float step

TensorLean's semantics computes every float operation exactly; its error analysis
(`Reconstruct.Numerics`) gives the hardware's result of each one: rounded to its format by its
mode (`hwFit`), and, where the PTX ISA leaves it open, a given function (`Unspecified`). For the
tensor core that function is MMA-Sim's fused dot-add or the sm_120 variant (`MmaBf16`), an assumption
about the GPU beyond the ISA. The GEMM's output takes three kinds of step:

- an `mma` (bf16 elements, a zero f32 accumulator): `mma_leaf`, within `rhoM` of its products'
  magnitudes and `tauM` absolute;
- `add.f32` to nearest: `hw_add`, and over an add tree `tree_hw`, within `(1+u)^H` of the leaves'
  errors, `(1+u)^H - 1` of their magnitudes and `e32` per node;
- the `cvt` to bf16 to nearest: `hw_cvt`. -/

namespace Sol.TcAnyM.ErrB
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- One `add.f32` (to nearest, no `.ftz`) on the hardware: its operands' exact sum, rounded. -/
theorem hw_add (U : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) {u v : Val 𝕜} {x y r : 𝕜}
    (hu : FP.ofVal .fp32 u = some (x : ExtReal 𝕜)) (hv : FP.ofVal .fp32 v = some (y : ExtReal 𝕜))
    (hr : hwFit .f32 {} ((x + y : 𝕜) : ExtReal 𝕜) = some (r : ExtReal 𝕜)) :
    Fn2.hwEvalWithInf U env M (.fbin .add {} .f32) u v = some (.num .fp32 (r : ExtReal 𝕜)) := by
  apply fn2_hwEvalWithInf_of_some
  have hu' := elem_of_ofVal (ty := .f32) rfl hu
  have hv' := elem_of_ofVal (ty := .f32) rfl hv
  simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ (rfl : FTy.f32.packed = false),
    hu', hv', Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe]
  simp only [flushVal, FP.bin, FP.add, FTy.fmt, Bool.false_eq_true, false_and, ↓reduceIte]
  simp only [Option.bind_some, hr, Option.map_some]

def leaves : SymTerm → List Var
  | .var v => [v]
  | .app2 _ a b => leaves a ++ leaves b
  | _ => []

/-- An add tree of the kernel's epilogue: `add.f32` (to nearest, no `.ftz`) over 0 and `mma` products. -/
def addTreeH : SymTerm → Bool
  | .const 0 => true
  | .var (.warpValue _ p 0) => p % 16 == 6
  | .app2 (.fbin .add m .f32) a b => m == {} && addTreeH a && addTreeH b
  | _ => false

def nodes : SymTerm → Nat
  | .app2 _ a b => nodes a + nodes b + 1
  | _ => 0

def height : SymTerm → Nat
  | .app2 _ a b => max (height a) (height b) + 1
  | _ => 0

/-- f32's unit roundoff, to nearest. -/
abbrev u32 : 𝕜 := roundUnit FloatFormat.fp32 none
/-- f32's absolute rounding error near zero, to nearest. -/
abbrev e32 : 𝕜 := fitEta FloatFormat.fp32 ({} : FMods)

theorem u32_nonneg : (0 : 𝕜) ≤ u32 := by simp only [u32, roundUnit]; positivity
theorem e32_nonneg : (0 : 𝕜) ≤ e32 := by simp only [e32, fitEta, roundEta]; positivity

/-- An add tree on the hardware: within `(1+u)^H` of its leaves' errors, `(1+u)^H - 1` of their
magnitudes, and one `e32` per node. -/
theorem tree_hw (U : Unspecified 𝕜) {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {fE fH δ : Var → 𝕜} :
    ∀ (H : Nat) (t : SymTerm), addTreeH t = true → height t ≤ H →
      (∀ v ∈ leaves t, env v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧ |fH v - fE v| ≤ δ v) →
      (1 + u32) ^ H * (((leaves t).map δ).sum + ((leaves t).map fun v => |fE v|).sum)
        + nodes t * (1 + u32) ^ H * e32 ≤ FloatFormat.fp32.maxFinite →
      ∃ w h, t.hwVal U env M = some w ∧ FP.ofVal .fp32 w = some ((h : 𝕜) : ExtReal 𝕜) ∧
        |h - ((leaves t).map fE).sum| ≤ (1 + u32) ^ H * ((leaves t).map δ).sum
          + ((1 + u32) ^ H - 1) * ((leaves t).map fun v => |fE v|).sum + nodes t * (1 + u32) ^ H * e32 ∧
        (0 < nodes t → w = .num .fp32 ((h : 𝕜) : ExtReal 𝕜)) := by
  intro H t
  induction t generalizing H with
  | const z =>
    intro ht _ _ _
    have hz : z = 0 := by
      unfold addTreeH at ht; split at ht <;> first | (rename_i he; cases he; rfl) | simp_all
    subst hz
    refine ⟨.int 0, 0, rfl, Sol.TcAnyM.ThreadM.ofVal_zeroT, ?_, fun h => absurd h (by simp [nodes])⟩
    simp [leaves, nodes]
  | var v =>
    intro _ _ hl _
    obtain ⟨he, hd⟩ := hl v (by simp [leaves])
    refine ⟨_, fH v, he, by simp [FP.ofVal], ?_, fun h => absurd h (by simp [nodes])⟩
    have hq : (1 : 𝕜) ≤ (1 + u32) ^ H := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
    have hd0 : 0 ≤ δ v := le_trans (abs_nonneg _) hd
    simp only [leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nodes,
      Nat.cast_zero, zero_mul]
    nlinarith [abs_nonneg (fE v)]
  | app1 _ _ => intro ht; simp [addTreeH] at ht
  | app3 _ _ _ _ => intro ht; simp [addTreeH] at ht
  | unknown => intro ht; simp [addTreeH] at ht
  | app2 f a b iha ihb =>
    intro ht hH hl hov
    have hx : f = .fbin .add {} .f32 ∧ addTreeH a = true ∧ addTreeH b = true := by
      unfold addTreeH at ht
      split at ht
      all_goals first
        | (rename_i m a' b' he
           obtain ⟨h1, h2, h3⟩ := he
           simp only [Bool.and_eq_true, beq_iff_eq] at ht
           exact ⟨by rw [h1, ht.1.1], h2 ▸ ht.1.2, h3 ▸ ht.2⟩)
        | simp_all
    obtain ⟨rfl, hta, htb⟩ := hx
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by simp only [height] at hH; omega⟩
    have hHa : height a ≤ H' := by simp only [height] at hH; omega
    have hHb : height b ≤ H' := by simp only [height] at hH; omega
    have hu0 := u32_nonneg (𝕜 := 𝕜)
    have he0 := e32_nonneg (𝕜 := 𝕜)
    set q' : 𝕜 := (1 + u32) ^ H' with hq'
    have hq1 : (1 : 𝕜) ≤ q' := one_le_pow₀ (by linarith)
    have hqq : (1 + u32 : 𝕜) ^ (H' + 1) = (1 + u32) * q' := by rw [pow_succ, hq', mul_comm]
    rw [hqq] at hov ⊢
    have hla : ∀ v ∈ leaves a, env v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧ |fH v - fE v| ≤ δ v :=
      fun v hv => hl v (by simp [leaves, hv])
    have hlb : ∀ v ∈ leaves b, env v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧ |fH v - fE v| ≤ δ v :=
      fun v hv => hl v (by simp [leaves, hv])
    have hδa : 0 ≤ ((leaves a).map δ).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact le_trans (abs_nonneg _) (hla v hv).2)
    have hδb : 0 ≤ ((leaves b).map δ).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact le_trans (abs_nonneg _) (hlb v hv).2)
    have hMa : 0 ≤ ((leaves a).map fun v => |fE v|).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
    have hMb : 0 ≤ ((leaves b).map fun v => |fE v|).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
    simp only [leaves, nodes, List.map_append, List.sum_append, Nat.cast_add, Nat.cast_one] at hov ⊢
    set Δa := ((leaves a).map δ).sum
    set Δb := ((leaves b).map δ).sum
    set Ma := ((leaves a).map fun v => |fE v|).sum
    set Mb := ((leaves b).map fun v => |fE v|).sum
    set Na : 𝕜 := (nodes a : 𝕜)
    set Nb : 𝕜 := (nodes b : 𝕜)
    have hNa : (0 : 𝕜) ≤ Na := Nat.cast_nonneg _
    have hNb : (0 : 𝕜) ≤ Nb := Nat.cast_nonneg _
    have hq0 : (0 : 𝕜) ≤ q' := by linarith
    have p1 : 0 ≤ q' * (u32 * (Δa + Ma) + (1 + u32) * (Δb + Mb)) := by positivity
    have p2 : 0 ≤ q' * e32 * (u32 * Na + (1 + u32) * (Nb + 1)) := by positivity
    have p1' : 0 ≤ q' * (u32 * (Δb + Mb) + (1 + u32) * (Δa + Ma)) := by positivity
    have p2' : 0 ≤ q' * e32 * (u32 * Nb + (1 + u32) * (Na + 1)) := by positivity
    have hova : q' * (Δa + Ma) + Na * q' * e32 ≤ FloatFormat.fp32.maxFinite := by
      linear_combination hov + p1 + p2
    have hovb : q' * (Δb + Mb) + Nb * q' * e32 ≤ FloatFormat.fp32.maxFinite := by
      linear_combination hov + p1' + p2'
    obtain ⟨wa, xa, hwa, hxa, hEa, -⟩ := iha H' hta hHa hla hova
    obtain ⟨wb, xb, hwb, hxb, hEb, -⟩ := ihb H' htb hHb hlb hovb
    set ea := ((leaves a).map fE).sum
    set eb := ((leaves b).map fE).sum
    have hea : |ea| ≤ Ma := by
      exact abs_sum_map_le (leaves a) fE
    have heb : |eb| ≤ Mb := by
      exact abs_sum_map_le (leaves b) fE
    have hy : |xa + xb| ≤ Ma + Mb + (q' * Δa + (q' - 1) * Ma + Na * q' * e32) + (q' * Δb + (q' - 1) * Mb + Nb * q' * e32) := by
      have h1 : |xa| ≤ Ma + (q' * Δa + (q' - 1) * Ma + Na * q' * e32) := by
        have := abs_sub_abs_le_abs_sub xa ea; linarith
      have h2 : |xb| ≤ Mb + (q' * Δb + (q' - 1) * Mb + Nb * q' * e32) := by
        have := abs_sub_abs_le_abs_sub xb eb; linarith
      exact (abs_add_le _ _).trans (by linarith)
    have p3 : 0 ≤ u32 * q' * (Δa + Δb + (Ma + Mb)) + q' * e32 * (u32 * (Na + Nb) + (1 + u32)) := by positivity
    have hmarg : |xa + xb| ≤ FloatFormat.fp32.maxFinite := by
      linear_combination hy + hov + p3
    obtain ⟨r, hr⟩ := hwFit_some_of_abs_le (𝕜 := 𝕜) .f32 false (z := xa + xb) hmarg
    have hr' : hwFit .f32 {} ((xa + xb : 𝕜) : ExtReal 𝕜) = some (r : ExtReal 𝕜) := hr
    have hrerr := abs_hwFit_sub_le (𝕜 := 𝕜) .f32 {} hr' hmarg
    refine ⟨.num .fp32 (r : ExtReal 𝕜), r, ?_, by simp [FP.ofVal], ?_, fun _ => rfl⟩
    · simp only [SymTerm.hwVal, hwa, hwb, Option.bind_eq_bind, Option.bind_some]
      exact hw_add U env M hxa hxb hr'
    · have hru : |r - (xa + xb)| ≤ u32 * |xa + xb| + e32 := hrerr
      have hsplit : |r - (ea + eb)| ≤ |r - (xa + xb)| + |xa - ea| + |xb - eb| := by
        have := abs_add_three (r - (xa + xb)) (xa - ea) (xb - eb)
        have e : r - (xa + xb) + (xa - ea) + (xb - eb) = r - (ea + eb) := by ring
        rw [e] at this; exact this
      have huy : u32 * |xa + xb| ≤ u32 * (Ma + Mb + (q' * Δa + (q' - 1) * Ma + Na * q' * e32) +
          (q' * Δb + (q' - 1) * Mb + Nb * q' * e32)) := mul_le_mul_of_nonneg_left hy hu0
      have hq2 : (1 : 𝕜) ≤ (1 + u32) * q' := by nlinarith
      have hqe : e32 ≤ (1 + u32) * q' * e32 := by
        calc e32 = 1 * e32 := by ring
          _ ≤ (1 + u32) * q' * e32 := mul_le_mul_of_nonneg_right hq2 he0
      linear_combination hsplit + hru + huy + hEa + hEb + hqe

/-- One `mma`'s relative error: MMA-Sim's `FDA(25)` over 16 products, rounded toward zero to f32. -/
abbrev rhoM : 𝕜 := ((16 : ℕ) + 1) * 2 ^ (-(25 : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ)))
  + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))
/-- The products' padding for elements at most `amax`. -/
abbrev padM (amax : 𝕜) : 𝕜 := 2 ^ FloatFormat.fp32.emin + 2 ^ FloatFormat.bf16.emin * (amax + amax)
  + 2 ^ FloatFormat.bf16.emin * 2 ^ FloatFormat.bf16.emin
/-- One `mma`'s absolute error, and the f32 fit of its result. -/
abbrev tauM (amax : 𝕜) : 𝕜 := ((16 : ℕ) + 1) * 2 ^ (-(25 : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * padM amax
  + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1) + ((Dy.flushEta FloatFormat.fp32 false).toField : 𝕜)

/-- The tensor core's `mma.sync` accumulation of bf16 elements into f32, as an assumption about the
GPU: MMA-Sim's model (`Unspecified.TensorCoreModel`; Hopper and datacenter Blackwell, arXiv:2511.10909)
or the one measured bit for bit on sm_120 (`Unspecified.Sm120Model`: the same, with the alignment
exponent at least `-133`). -/
def MmaBf16 (U : Unspecified 𝕜) : Prop := U.TensorCoreModel ∨ U.Sm120Model

/-- One `mma` output element under either model, against its exact 16-term sum. -/
theorem mma_err (U : Unspecified 𝕜) (htc : MmaBf16 U) (Pr : List (𝕜 × 𝕜)) (amax : 𝕜) (ham0 : 0 ≤ amax)
    (hA : ∀ p ∈ Pr, |p.1| ≤ amax) (hB : ∀ p ∈ Pr, |p.2| ≤ amax) :
    |(U.mma .bf16 0 Pr : 𝕜) - (0 + (Pr.map fun p => p.1 * p.2).sum)| ≤
      ((Pr.length + 1) * 2 ^ (-((25 : ℕ) : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ)))
          + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * (|(0 : 𝕜)| + (Pr.map fun p => |p.1 * p.2|).sum)
        + (Pr.length + 1) * 2 ^ (-((25 : ℕ) : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * padM amax
        + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1) := by
  have hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ padM amax := by
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.bf16.emin * (amax + amax) := by positivity
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.bf16.emin * 2 ^ FloatFormat.bf16.emin := by positivity
    simp only [padM]; linarith
  have hpadP : 2 ^ FloatFormat.bf16.emin * (amax + amax) + 2 ^ FloatFormat.bf16.emin * 2 ^ FloatFormat.bf16.emin ≤
      padM amax := by
    have : (0 : 𝕜) ≤ 2 ^ FloatFormat.fp32.emin := by positivity
    simp only [padM]; linarith
  rcases htc with h | h
  · rw [h.ofHalf .bf16 0 Pr (Or.inl rfl)]
    exact abs_fusedDotAdd_sub_le 25 .bf16 (0 : 𝕜) Pr amax amax (padM amax) hA hB hpadC hpadP
  · rw [h 0 Pr]
    have h0 : (2 : 𝕜) ^ (-133 : ℤ) ≤ padM amax := by
      refine le_trans ?_ hpadC
      exact zpow_le_zpow_right₀ (by norm_num) (by decide)
    exact abs_fusedDotAddFloor_sub_le 25 FloatFormat.fp32.p .bf16 (-133) (0 : 𝕜) Pr amax amax (padM amax)
      hA hB hpadC hpadP h0

/-- One `mma` output element on the hardware (either model, a zero accumulator): within `rhoM` of
its products' magnitudes and `tauM` of their exact sum, once fitted to f32. -/
theorem mma_leaf (U : Unspecified 𝕜) (htc : MmaBf16 U) (Pr : List (𝕜 × 𝕜)) (hlen : Pr.length = 16)
    (amax : 𝕜) (hA : ∀ p ∈ Pr, |p.1| ≤ amax) (hB : ∀ p ∈ Pr, |p.2| ≤ amax)
    (hsm : |(U.mma .bf16 0 Pr : 𝕜)| ≤ FloatFormat.fp32.maxFinite) :
    ∃ r : 𝕜, FP.fit .f32 {} ((U.mma .bf16 0 Pr : 𝕜) : ExtReal 𝕜) = some (r : ExtReal 𝕜) ∧
      |r - (Pr.map fun p => p.1 * p.2).sum| ≤ rhoM * (Pr.map fun p => |p.1 * p.2|).sum + tauM amax := by
  obtain ⟨r, hr⟩ := fit_some_of_abs_le (𝕜 := 𝕜) .f32 false hsm
  refine ⟨r, hr, ?_⟩
  have hfit := fit_exact_le (𝕜 := 𝕜) .f32 false hsm hr
  have ha0 : 0 ≤ amax := by
    rcases Pr with _ | ⟨p, _⟩
    · simp at hlen
    · exact le_trans (abs_nonneg _) (hA p (by simp))
  have hdot := mma_err U htc Pr amax ha0 hA hB
  rw [hlen] at hdot
  simp only [zero_add, abs_zero] at hdot
  have htri : |r - (Pr.map fun p => p.1 * p.2).sum| ≤ |r - (U.mma .bf16 0 Pr : 𝕜)| +
      |(U.mma .bf16 0 Pr : 𝕜) - (Pr.map fun p => p.1 * p.2).sum| := abs_sub_le _ _ _
  simp only [FTy.fmt] at hfit
  simp only [rhoM, tauM]
  push_cast at hdot ⊢
  linarith


/-- The `cvt.rn.bf16.f32` on the hardware: the f32 value rounded to bf16. -/
theorem hw_cvt (U : Unspecified 𝕜) (M : Mem 𝕜) {v : Val 𝕜} {x r : 𝕜}
    (hv : FP.ofVal .fp32 v = some (x : ExtReal 𝕜)) (hr : hwFit .bf16 {} (x : ExtReal 𝕜) = some (r : ExtReal 𝕜)) :
    Fn1.hwEvalWithInf U M (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) v = some (.num .bf16 (r : ExtReal 𝕜)) := by
  apply fn1_hwEvalWithInf_of_some
  have h := hwCvtToFloat_scalar (𝕜 := 𝕜) .bf16 .f32 rfl v
  simp only [FTy.width] at h
  simp only [Fn1.hwEval, h, FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte, FTy.fmt, hv, Option.bind_some, hr,
    Option.map_some]

/-- bf16's unit roundoff, to nearest. -/
abbrev u16 : 𝕜 := roundUnit FloatFormat.bf16 none
/-- bf16's absolute rounding error near zero, to nearest. -/
abbrev e16 : 𝕜 := fitEta FloatFormat.bf16 ({} : FMods)

/-! ## The constants' sizes -/

theorem u32_eq : (u32 : 𝕜) = 2 ^ (-(24 : ℤ)) := by
  simp [u32, roundUnit, FloatFormat.p, FloatFormat.fp32]
theorem q_le : (1 + (u32 : 𝕜)) ^ 16 ≤ 2 := by
  rw [u32_eq]
  have h : (2 : 𝕜) ^ (-(24 : ℤ)) = 1 / 16777216 := by norm_num [zpow_neg]
  rw [h]; norm_num
theorem rhoM_le : (rhoM : 𝕜) ≤ 1 := by
  simp only [rhoM, FloatFormat.p, FloatFormat.fp32]; norm_num [zpow_neg]
theorem maxF32_ge : (2 : 𝕜) ^ (127 : ℕ) ≤ FloatFormat.fp32.maxFinite := by
  simp only [FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.fp32]; norm_num
theorem maxF16_ge : (2 : 𝕜) ^ (127 : ℕ) ≤ FloatFormat.bf16.maxFinite := by
  simp only [FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.bf16]; norm_num
theorem tauM_le {amax : 𝕜} (h0 : 0 ≤ amax) (h1 : amax ≤ 2 ^ (40 : ℕ)) : tauM amax ≤ 1 := by
  simp only [tauM, padM, FloatFormat.p, FloatFormat.emin, FloatFormat.fp32, FloatFormat.bf16, Dy.flushEta_toField]
  have hp : (2:𝕜) ^ FloatFormat.bf16.emin * (amax + amax) ≤ 2 ^ (-(126:ℤ)) * (2 * 2 ^ (40:ℕ)) := by
    have he : (2:𝕜) ^ FloatFormat.bf16.emin = 2 ^ (-(126:ℤ)) := by
      simp only [FloatFormat.emin, FloatFormat.bf16]; norm_num
    rw [he]; gcongr; linarith
  norm_num [zpow_neg] at hp ⊢
  nlinarith [hp]
theorem e32_le : (e32 : 𝕜) ≤ 1 := by
  simp only [e32, fitEta, roundEta, FloatFormat.p, FloatFormat.emin, FloatFormat.fp32]; norm_num
theorem e16_le : (e16 : 𝕜) ≤ 1 := by
  simp only [e16, fitEta, roundEta, FloatFormat.p, FloatFormat.emin, FloatFormat.bf16]; norm_num
end Sol.TcAnyM.ErrB
