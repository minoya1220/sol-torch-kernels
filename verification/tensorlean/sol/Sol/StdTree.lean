import Sol.StdFinal
import Sol.VarTpl
import Sol.Red128Fill

/-!
# The 128-lane row standard deviation's output as an explicit Welford expression

`std128_f32_tree`: `Sol.VarTree`'s statement for the `std` kernel, which is the `var` kernel with a
final `sqrt.rn.f32`. Output cell `65536 + 4 r` holds the value of `stdOut r = sqrt (varOut r)`, a term
with no variables built from the row's elements by the kernel's Welford steps (`Sol.VarTpl`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open PtxSem.Symbolic.Reconstruct.PureCert
open Sol.VarTpl

namespace Sol.Std
open Sol.Red128.Kernel (bflySrc ldSrc xel)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Filling templates with three-value states -/

def ap (tpl : Nat → SymTerm) (a b : Nat → SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 3 then a i else if i < 6 then b (i - 3) else .unknown) (tpl k)

def upd (s : Nat → SymTerm) (x : SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 3 then s i else if i = 3 then x else .unknown) (updT k)

/-! ## The specification: terms with no variables -/

def init (_ : Nat) : SymTerm := .const 0

/-- Lane `j`'s state after its loop and the merge of its four accumulators. -/
def specP (j : Nat) : Nat → SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := upd (upd init (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  ap mrg2 (ap mrg1 (acc 0) (acc 2)) (ap mrg1 (acc 1) (acc 3))

/-- The template of butterfly `s` before the barrier. -/
def cT (s : Nat) : Nat → SymTerm := if s = 0 then mrg2 else bfly

/-- Lane `j`'s state after `s` butterflies. -/
def TT : Nat → Nat → Nat → SymTerm
  | 0, j, k => specP j k
  | s + 1, j, k => ap (cT s) (TT s j) (TT s (bflySrc (2 ^ s) j)) k

/-- After the barrier and the first butterfly. -/
def UU1 (j : Nat) (k : Nat) : SymTerm :=
  ap post (TT 5 (ldSrc j)) (TT 5 (ldSrc (bflySrc 1 j))) k

/-- The kernel's `sqrt.rn.f32`. -/
def fsqrtF : Fn1 := .fun1 .sqrt fo .f32

/-- Team `r`'s variance: the last butterfly between lanes `128 r` and `128 r + 2`, and the correction. -/
def varOut (r : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 3 then UU1 (128 * r) i else if i < 6 then UU1 (128 * r + 2) (i - 3) else .unknown) outT

/-- Team `r`'s output: the square root of the variance. -/
def stdOut (r : Nat) : SymTerm := .app1 fsqrtF (varOut r)

/-! ## The kernel's terms, checked against the templates -/

def site (s : Nat) : Nat := 220 + 13 * s

/-- The steps above, for the shared proof (`Sol.Red128Fill`). -/
def M : Red128.Merge := { n := 3, updT, mrg1, mrg2, bfly0 := mrg2, bfly, post }

theorem TT_eq : ∀ s, TT s = M.TT s
  | 0 => rfl
  | s + 1 => by funext j k; simp only [TT, TT_eq s]; rfl

/-- Where the kernel exchanges its values. -/
def w : Red128.Sites := { bf := site, st := 290, ld := 300, u0 := 303, u1 := 316 }

set_option maxHeartbeats 0 in
theorem shape_ok : K.fillShape M w = true ∧
    Sol.AddConc.teq (K.out 0).val (.app1 fsqrtF (Sol.fill (K.kArgs M w) outT)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP_ok : K.fillLanes M w = true := by decide +kernel

theorem stdOut_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    (K.out 0).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (stdOut r).evalVal (fun _ => none) M₀ := by
  rw [Sol.AddConc.eq_of_teq shape_ok.2, show stdOut r = .app1 fsqrtF (Sol.fill (M.lastArgs r) outT) by simp only [stdOut, varOut, UU1, TT_eq]; rfl]
  simp only [SymTerm.evalVal, Red128.Kernel.args_eval ok shape_ok.1 specP_ok hF.toK M₀ c hr (t := outT) (by decide)]

theorem std128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat), r < 2 → ∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
      ∀ u, (stdOut r).evalVal (fun _ => none) M₀ = some u → Val.Agree .w32 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := std128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  exact ⟨v, hrd, fun u hu => hag u (by rw [stdOut_eval hF M₀ (c0 hF) r hr]; exact hu)⟩

end Sol.Std

#print axioms Sol.Std.std128_f32_tree
