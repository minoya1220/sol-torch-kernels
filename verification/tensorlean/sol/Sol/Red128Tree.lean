import Sol.Red128Sound
import Sol.FoldC3

/-!
# Reductions with a 128-lane team per row: from the kernel's terms to a merge tree

`Kernel.fixed_launch` gives an output as the kernel's own final term, whose variables stand for values received
from other lanes. A `*Tree` file restates it as a tree over the input cells. This file holds what those proofs
share: the checks that a received value is a named term at a named lane (`pulls`, `pairs`, `chain`), what the
checks imply (`pulls_eval`, `chain_eval`), the step from a lane's term to its closed specification
(`lane_eval`), and the lanes that lane `128 r` combines after the barrier (`team_src`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open Sol.RowSum (foldC3 foldC3_eval)
open Sol.AddConc (teq eq_of_teq)
open PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.Red128.Kernel

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {K : Kernel}

/-- Element `c` of row `r` of `x` (row-major fp32 at byte 4096, rows of 1024): half `c % 2` of the
64-bit cell at `4096 + 4096 r + 8 (c / 2)`. -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64) (.app1 (.initCell .w64) (.const ((4096 + 4096 * r + 8 * (c / 2) : Nat) : ℤ)))

/-- The warp lane whose value lane `t` loads after the barrier: lane 0 of warp `4 (t / 128) + t % 4`. -/
def ldSrc (t : Nat) : Nat := 32 * (4 * (t / 128) + t % 4)

variable (K) in
/-- The term that lane `t` sends at shuffle `x`. -/
def sent (x : Nat) : SymTerm := match findOwn (.warpValue x 1 0) K.stgs with | some (_, T) => T | none => .unknown

variable (K) in
/-- Every lane `t` receives in `v` the value of `T` at lane `src t`. -/
def pulls (v : Var) (T : SymTerm) (src : Nat → Nat) : Bool :=
  match findPull v K.stgs with
  | some (src', T') => teq T' T && (List.range 256).all fun t => src' t == src t
  | none => false

variable (K) in
/-- Shuffle `x` sends `T`, and lane `t` receives it from lane `src t`. -/
def pairs (x : Nat) (T : SymTerm) (src : Nat → Nat) : Bool :=
  teq (K.sent x) T && K.pulls (.warpValue x 0 0) T src

variable (K) in
/-- Shuffle `x s` is butterfly `s` of the terms `T s`, for each `s < n`. -/
def chain (n : Nat) (x : Nat → Nat) (T : Nat → SymTerm) : Bool :=
  (List.range n).all fun s => K.pairs (x s) (T s) (bflySrc (2 ^ s))

variable (K) in
/-- The valuation of the received values is not read by `S j`. -/
def closedAt (S : Nat → SymTerm) (j : Nat) : Bool :=
  envFreeT (S j) && !((S j).mentions (inVars (K.stgs.map Stg.var)))

theorem all256 {p : Nat → Bool} (h : (List.range 256).all p = true) (j : Fin K.E.ntid) : p j.val = true :=
  List.all_eq_true.mp h j.val (List.mem_range.mpr (lt256 j))

theorem pulls_eval (hK : K.Ok) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {v : Var} {T : SymTerm}
    {src : Nat → Nat} (h : K.pulls v T src = true) (j : Fin K.E.ntid) :
    K.envR2 L M₀ c j v = T.evalVal (K.envR2 L M₀ c (srcFin src j)) M₀ := by
  unfold pulls at h
  split at h
  · rename_i src' T' hf
    simp only [Bool.and_eq_true] at h
    have hj : src' j.val = src j.val := beq_iff_eq.mp (all256 h.2 j)
    rw [envR2, stgEnvs_pull M₀ hK.steps.1 (findPull_mem hf), ← envR2, eq_of_teq h.1]
    simp only [srcFin, hj]
  · cases h

/-- A lane's term `T` that folds to `S j` on every lane `j` has `S j`'s value, in which no received value occurs. -/
theorem lane_eval (hK : K.Ok) {L : Launch 𝕜} (hF : K.FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    {T : SymTerm} {S : Nat → SymTerm} (h : ((List.range 256).all fun j => teq (foldC3 (K.ceT j) T) (S j)) = true)
    (hS : (List.range 256).all (K.closedAt S) = true) (j : Fin K.E.ntid) :
    T.evalVal (K.envR2 L M₀ c j) M₀ = (S j.val).evalVal (gridEnvV L K.E.ntid c j) M₀ := by
  have hc := all256 hS j
  simp only [closedAt, Bool.and_eq_true, Bool.not_eq_true'] at hc
  rw [← foldC3_eval (ceT_sound2 hK.steps.1 hK.steps.2.1 hK.steps.2.2.1 hF M₀ c j) T, eq_of_teq (all256 h j)]
  exact evalVal_congr_P (P := inVars (K.stgs.map Stg.var)) M₀
    (fun v hv => stgEnvs_other M₀ K.stgs _ j v (by simpa [inVars] using hv)) _ hc.1 hc.2

/-- Butterflies: if stage `s + 1`'s term combines stage `s`'s with the received value the way `V` does, every
stage's term has `V`'s value. -/
theorem chain_eval (hK : K.Ok) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) {n : Nat} {x : Nat → Nat}
    {T : Nat → SymTerm} {V : Nat → Fin K.E.ntid → Option (Val 𝕜)} (h : K.chain n x T = true)
    (h0 : ∀ j, (T 0).evalVal (K.envR2 L M₀ c j) M₀ = V 0 j)
    (hs : ∀ s j, (T s).evalVal (K.envR2 L M₀ c j) M₀ = V s j →
      K.envR2 L M₀ c j (.warpValue (x s) 0 0) = V s (srcFin (bflySrc (2 ^ s)) j) →
      (T (s + 1)).evalVal (K.envR2 L M₀ c j) M₀ = V (s + 1) j) :
    ∀ s, s ≤ n → ∀ j, (T s).evalVal (K.envR2 L M₀ c j) M₀ = V s j
  | 0, _, j => h0 j
  | s + 1, hn, j => by
    have ih := chain_eval hK M₀ c h h0 hs s (by omega)
    have hp := List.all_eq_true.mp h s (List.mem_range.mpr hn)
    simp only [pairs, Bool.and_eq_true] at hp
    exact hs s j (ih j) (by rw [pulls_eval hK M₀ c hp.2 j, ih])

/-- A lane. -/
abbrev lane (k : Nat) (hk : k < 256) : Fin K.E.ntid := ⟨k, hk⟩

theorem srcFin_lane {src : Nat → Nat} {j k : Nat} (hj : j < 256) (hk : k < 256) (h : src j = k) :
    srcFin src (lane (K := K) j hj) = lane k hk := by
  unfold srcFin; rw [dite_eq_left (by rw [h]; exact hk)]; exact Fin.ext h

/-- After the barrier, lane `128 r` combines the values that lanes `128 r` to `128 r + 3` loaded, which are the
values of warps `4 r` to `4 r + 3`. -/
theorem team_src (r : Nat) (hr : r < 2) :
    srcFin (bflySrc (2 ^ 1)) (lane (K := K) (128 * r) (by omega)) = lane (128 * r + 2) (by omega) ∧
    srcFin (bflySrc (2 ^ 0)) (lane (K := K) (128 * r) (by omega)) = lane (128 * r + 1) (by omega) ∧
    srcFin (bflySrc (2 ^ 0)) (lane (K := K) (128 * r + 2) (by omega)) = lane (128 * r + 3) (by omega) ∧
    srcFin ldSrc (lane (K := K) (128 * r) (by omega)) = lane (32 * (4 * r)) (by omega) ∧
    srcFin ldSrc (lane (K := K) (128 * r + 1) (by omega)) = lane (32 * (4 * r + 1)) (by omega) ∧
    srcFin ldSrc (lane (K := K) (128 * r + 2) (by omega)) = lane (32 * (4 * r + 2)) (by omega) ∧
    srcFin ldSrc (lane (K := K) (128 * r + 3) (by omega)) = lane (32 * (4 * r + 3)) (by omega) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply srcFin_lane <;>
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide

end Sol.Red128.Kernel
