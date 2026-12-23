import Sol.DefCheck

/-! # Calibration of the float-definition checks

Each definition below is a copy of one in `PtxSem/Semantics/Float.lean` (or `FloatCodeIdioms.decodeF32`)
with one deliberate mistake. Each theorem proves, in `ℚ`, that the mistaken definition violates the
corresponding check in `Sol/DefCheck.lean`: had the semantics carried that mistake, the check would not
build. -/

open PtxSem.Semantics Spec.Numerics

namespace Sol.DefCalib
open Sol.DefCheck (E)

/-- `add` computing a difference. -/
def addMut {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((x - y : 𝕜) : ExtReal 𝕜)
  | none, some none | some none, none => none
  | none, _ | _, none => some ⊥
  | some none, _ | _, some none => some ⊤

/-- `sub` with its operands swapped. -/
def subMut {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((y - x : 𝕜) : ExtReal 𝕜)
  | _, _ => FP.add a (FP.neg b)

/-- `mul` computing a sum. -/
def mulMut {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((x + y : 𝕜) : ExtReal 𝕜)
  | _, _ => FP.mul a b

/-- `div` with its operands swapped. -/
def divMut {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => if x = 0 then none else some ((y / x : 𝕜) : ExtReal 𝕜)
  | _, _ => FP.div a b

/-- `fma` adding before it multiplies. -/
def fmaMut {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (a b c : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  (FP.add b c).bind (FP.mul a ·)

/-- The fp32 decoder with its exponent bias off by one. -/
def decodeMut {𝕜 : Type} [Field 𝕜] (n : ℕ) : Option 𝕜 :=
  let sign : 𝕜 := if n / 2 ^ 31 = 1 then -1 else 1
  if FloatCodeIdioms.expField n = 255 then none
  else if FloatCodeIdioms.expField n = 0 then some (sign * FloatCodeIdioms.mantField n * 2 ^ (-149 : ℤ))
  else some (sign * (2 ^ 23 + FloatCodeIdioms.mantField n) * 2 ^ ((FloatCodeIdioms.expField n : ℤ) - 151))

/-- Two finite values differ as extended reals when they differ as numbers. -/
theorem some_E_ne {x y : ℚ} (h : x ≠ y) : some (E x) ≠ some (E y) := by
  intro he
  simp only [Option.some.injEq, E, WithBot.coe_inj, WithTop.coe_inj] at he
  exact h he

theorem add_caught : addMut (E (1 : ℚ)) (E 2) ≠ some (E 3) :=
  some_E_ne (x := 1 - 2) (by norm_num)
theorem sub_caught : subMut (E (1 : ℚ)) (E 3) ≠ some (E (-2)) :=
  some_E_ne (x := 3 - 1) (by norm_num)
theorem mul_caught : mulMut (E (2 : ℚ)) (E 3) ≠ some (E 6) := by
  show some (E ((2 : ℚ) + 3)) ≠ _; norm_num [E]
theorem div_caught : divMut (E (3 : ℚ)) (E 2) ≠ some (E (3 / 2)) := by
  simp [divMut, E]; norm_num
theorem fma_caught : fmaMut (E (2 : ℚ)) (E 3) (E 1) ≠ some (E 7) := by
  show some (E ((2 : ℚ) * (3 + 1))) ≠ _; norm_num [E]
theorem decode_caught :
    (decodeMut (𝕜 := ℚ) 0x3F800000).map E ≠ some (E (1 : ℚ)) := by
  norm_num [decodeMut, FloatCodeIdioms.expField, FloatCodeIdioms.mantField, E]

end Sol.DefCalib

#print axioms Sol.DefCheck.bits_one
#print axioms Sol.DefCheck.fma_ex
#print axioms Sol.DefCalib.add_caught
#print axioms Sol.DefCalib.decode_caught
