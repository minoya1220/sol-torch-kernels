import Sol.ALFinal
import Sol.VarTpl
import Sol.Red128Fill

/-!
# The 128-lane row `all` as an explicit expression

`all128_f32_tree`: in any finished run on the fixed launch, output byte `65536 + r` holds the value of
`allOut r`, a term with no variables built from the row's elements by the kernel's steps: each lane
`l` of team `r` keeps four accumulators, each updated with columns `4 l + k` and then `512 + 4 l + k`
(`updT`: 0.0 if the element is zero, else the accumulator; each starts at 1.0), merges them with
the kernel's min without a NaN test (`mx0`; `specP`), then five butterflies (`mx0` first, then `mx1`, the min with a
NaN test on its own value; `TT`), lane 0 of each warp stores its value, after the barrier lane `j`
loads warp `4 (j / 128) + j % 4`'s, one more butterfly (`UU1`), and the last butterfly, the kernel's
`cvt.rzi.u16.f32`, and the low byte the byte store writes (`allOut`). Its value depends on the initial
memory only.

The kernel's terms are checked against the templates one butterfly at a time (`shape_ok`), and the
per-lane values against `specP` on all 256 threads (`specP_ok`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open PtxSem.Symbolic.Reconstruct.PureCert
open Sol.VarTpl

namespace Sol.AL
open Sol.Red128.Kernel (bflySrc ldSrc xel)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## The kernel's steps as templates, and filling them with one-value states -/

/-- The kernel's `setp.eq.f32 x, 0` (ordered equal). -/
def feq0 (a b : SymTerm) : SymTerm := .app2 (.fsetp .eq false .f32 false) a b
/-- The kernel's `setp.ge.f32`. -/
def fge (a b : SymTerm) : SymTerm := .app2 (.fsetp .ge false .f32 false) a b
/-- The kernel's `setp.nan.f32 a, a`. -/
def fnan (a : SymTerm) : SymTerm := .app2 (.fsetp .nan true .f32 false) a a

/-- One element `x = h 1` into the state `h 0`: 0.0 if `x` is zero, else the state. -/
def updT : Nat → SymTerm := fun _ => sel (feq0 (h 1) (.const 0)) (.const 0) (h 0)
/-- The kernel's min without the NaN test: `b` if `a ≥ b`, else `a` (the merges and the first
butterfly). -/
def mx0 : Nat → SymTerm := fun _ => sel (fge (h 0) (h 1)) (h 1) (h 0)
/-- The kernel's min with the NaN test on its own value (the other butterflies). -/
def mx1 : Nat → SymTerm := fun _ => sel (fnan (h 0)) (h 1) (sel (fge (h 0) (h 1)) (h 1) (h 0))

/-- `cvt.rzi.u16.f32`. -/
def cvtF : Fn1 := .cvtData (some .rz) fo (.int false .w16) (.flt .f32) .w16 .w32

def ap (tpl : Nat → SymTerm) (a b : Nat → SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 1 then a i else if i < 2 then b (i - 1) else .unknown) (tpl k)

def upd (s : Nat → SymTerm) (x : SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 1 then s i else if i = 1 then x else .unknown) (updT k)

/-! ## The specification: terms with no variables -/

def init (_ : Nat) : SymTerm := .const 1065353216

/-- Lane `j`'s state after its loop and the merge of its four accumulators. -/
def specP (j : Nat) : Nat → SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := upd (upd init (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  ap mx0 (ap mx0 (acc 0) (acc 2)) (ap mx0 (acc 1) (acc 3))

/-- The template of butterfly `s` before the barrier. -/
def cT (s : Nat) : Nat → SymTerm := if s = 0 then mx0 else mx1

/-- Lane `j`'s state after `s` butterflies. -/
def TT : Nat → Nat → Nat → SymTerm
  | 0, j, k => specP j k
  | s + 1, j, k => ap (cT s) (TT s j) (TT s (bflySrc (2 ^ s) j)) k

/-- After the barrier and the first butterfly. -/
def UU1 (j : Nat) (k : Nat) : SymTerm :=
  ap mx1 (TT 5 (ldSrc j)) (TT 5 (ldSrc (bflySrc 1 j))) k

/-- The last butterfly's inputs: lanes `128 r` and `128 r + 2` after `post`. -/
def lastArgs (r : Nat) (i : Nat) : SymTerm :=
  if i < 1 then UU1 (128 * r) i else if i < 2 then UU1 (128 * r + 2) (i - 1) else .unknown

/-- Team `r`'s output byte: the last butterfly, `cvt.rzi.u16.f32`, and the low byte. -/
def allOut (r : Nat) : SymTerm := .app1 trunc8Fn (.app1 cvtF (Sol.fill (lastArgs r) (mx1 0)))

/-! ## The kernel's terms, checked against the templates -/

def site (s : Nat) : Nat := [359, 362, 367, 372, 377].getD s 0

/-- The steps above, for the shared proof (`Sol.Red128Fill`). -/
def M : Red128.Merge := { n := 1, init, updT, mrg1 := mx0, mrg2 := mx0, bfly0 := mx0, bfly := mx1, post := mx1 }

theorem TT_eq : ∀ s, TT s = M.TT s
  | 0 => rfl
  | s + 1 => by funext j k; simp only [TT, TT_eq s]; rfl

theorem lastArgs_eq (r : Nat) : lastArgs r = M.lastArgs r := by
  funext i; simp only [lastArgs, UU1, TT_eq]; rfl

/-- Where the kernel exchanges its values. -/
def w : Red128.Sites := { bf := site, st := 387, ld := 395, u0 := 396, u1 := 401 }

set_option maxHeartbeats 0 in
theorem shape_ok : K.fillShape M w = true ∧
    Sol.AddConc.teq (K.out 0).val (.app1 trunc8Fn (.app1 cvtF (Sol.fill (K.kArgs M w) (mx1 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP_ok : K.fillLanes M w = true := by decide +kernel

theorem allOut_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    (K.out 0).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (allOut r).evalVal (fun _ => none) M₀ := by
  rw [Sol.AddConc.eq_of_teq shape_ok.2, show allOut r = .app1 trunc8Fn (.app1 cvtF (Sol.fill (M.lastArgs r) (mx1 0))) by rw [allOut, lastArgs_eq]]
  simp only [SymTerm.evalVal, Red128.Kernel.args_eval ok shape_ok.1 specP_ok hF.toK M₀ c hr (t := (mx1 0)) (by decide)]

theorem all128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat), r < 2 → ∃ v, g_f.global.rd (outBase + r) = some ⟨.w8, v⟩ ∧
      ∀ u, (allOut r).evalVal (fun _ => none) M₀ = some u → Val.Agree .w8 u v) ∧
    (∀ a : Nat, a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a → g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := all128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨v, hrd, hag⟩ := hv r hr
  exact ⟨v, hrd, fun u hu => hag u (by rw [allOut_eval hF M₀ (c0 hF) r hr]; exact hu)⟩

end Sol.AL

#print axioms Sol.AL.all128_f32_tree
