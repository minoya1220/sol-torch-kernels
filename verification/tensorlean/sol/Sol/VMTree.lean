import Sol.VMFinal
import Sol.VMTpl
import Sol.Red128Fill

/-!
# The 128-lane row variance and mean as explicit Welford expressions

`varmean128_f32_tree`: in any finished run on the fixed launch, output cells `65536 + 4 r` and
`69632 + 4 r` hold the values of `varOut r` and `meanOut r`, terms with no variables built from the
row's elements by the kernel's steps (`Sol.VMTpl`): each lane `l` of team `r` keeps four four-value
states, each updated with columns `4 l + k` and then `512 + 4 l + k` (`updT`), merges them
`mrg2 (mrg1 s0 s2) (mrg1 s1 s3)` (`specP`), then five butterflies combine the warp's lanes (`bfly0`
first, then `bfly`; `TT`), lane 0 of each warp stores its state in four shared buffers, after the
barrier lane `j` loads warp `4 (j / 128) + j % 4`'s, one more butterfly (`post`; `UU1`), and the last
butterfly with the variance `M2 / max (n - 1, 0)` (`outT`) and the mean `rcp (1024.0) * s`
(`outM`). Their values depend on the initial memory only.

The kernel's terms are checked against the templates one butterfly at a time (`shape_ok`), and the
per-lane states against `specP` on all 256 threads (`specP_ok`).
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv Sol.WarpEnv2
open PtxSem.Symbolic.Reconstruct.PureCert
open Sol.VMTpl

namespace Sol.VM
open Sol.Red128.Kernel (bflySrc ldSrc xel)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Filling templates with four-value states -/

def ap (tpl : Nat → SymTerm) (a b : Nat → SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 4 then a i else if i < 8 then b (i - 4) else .unknown) (tpl k)

def upd (s : Nat → SymTerm) (x : SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 4 then s i else if i = 4 then x else .unknown) (updT k)

/-! ## The specification: terms with no variables -/

def init (_ : Nat) : SymTerm := .const 0

/-- Lane `j`'s state after its loop and the merge of its four accumulators. -/
def specP (j : Nat) : Nat → SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := upd (upd init (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  ap mrg2 (ap mrg1 (acc 0) (acc 2)) (ap mrg1 (acc 1) (acc 3))

/-- The template of butterfly `s` before the barrier. -/
def cT (s : Nat) : Nat → SymTerm := if s = 0 then bfly0 else bfly

/-- Lane `j`'s state after `s` butterflies. -/
def TT : Nat → Nat → Nat → SymTerm
  | 0, j, k => specP j k
  | s + 1, j, k => ap (cT s) (TT s j) (TT s (bflySrc (2 ^ s) j)) k

/-- After the barrier and the first butterfly. -/
def UU1 (j : Nat) (k : Nat) : SymTerm :=
  ap post (TT 5 (ldSrc j)) (TT 5 (ldSrc (bflySrc 1 j))) k

/-- The last butterfly's inputs: lanes `128 r` and `128 r + 2` after `post`. -/
def lastArgs (r : Nat) (i : Nat) : SymTerm :=
  if i < 4 then UU1 (128 * r) i else if i < 8 then UU1 (128 * r + 2) (i - 4) else .unknown

/-- Team `r`'s variance. -/
def varOut (r : Nat) : SymTerm := Sol.fill (lastArgs r) outT

/-- Team `r`'s mean. -/
def meanOut (r : Nat) : SymTerm := Sol.fill (lastArgs r) outM

/-! ## The kernel's terms, checked against the templates -/

def site (s : Nat) : Nat := 231 + 15 * s

/-- The steps above, for the shared proof (`Sol.Red128Fill`). -/
def M : Red128.Merge := { n := 4, updT, mrg1, mrg2, bfly0, bfly, post }

theorem TT_eq : ∀ s, TT s = M.TT s
  | 0 => rfl
  | s + 1 => by funext j k; simp only [TT, TT_eq s]; rfl

theorem lastArgs_eq (r : Nat) : lastArgs r = M.lastArgs r := by
  funext i; simp only [lastArgs, UU1, TT_eq]; rfl

/-- Where the kernel exchanges its values. -/
def w : Red128.Sites := { bf := site, st := 311, ld := 322, u0 := 326, u1 := 341 }

set_option maxHeartbeats 0 in
theorem shape_ok : K.fillShape M w = true ∧
    Sol.AddConc.teq (K.out 0).val (Sol.fill (K.kArgs M w) outT) = true ∧
    Sol.AddConc.teq (K.out 1).val (Sol.fill (K.kArgs M w) outM) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem specP_ok : K.fillLanes M w = true := by decide +kernel

theorem varOut_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    (K.out 0).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (varOut r).evalVal (fun _ => none) M₀ := by
  rw [Sol.AddConc.eq_of_teq shape_ok.2.1, show varOut r = Sol.fill (M.lastArgs r) outT by rw [varOut, lastArgs_eq]]
  simp only [SymTerm.evalVal, Red128.Kernel.args_eval ok shape_ok.1 specP_ok hF.toK M₀ c hr (t := outT) (by decide)]

theorem meanOut_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r : Nat) (hr : r < 2) :
    (K.out 1).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (meanOut r).evalVal (fun _ => none) M₀ := by
  rw [Sol.AddConc.eq_of_teq shape_ok.2.2, show meanOut r = Sol.fill (M.lastArgs r) outM by rw [meanOut, lastArgs_eq]]
  simp only [SymTerm.evalVal, Red128.Kernel.args_eval ok shape_ok.1 specP_ok hF.toK M₀ c hr (t := outM) (by decide)]

theorem varmean128_f32_tree (L : Launch 𝕜) (hF : FixedLaunch L) (M₀ : Mem 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hfit : ∀ a w v, M₀.load a w = some v → v.IntFits w)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (∀ (r : Nat), r < 2 →
      (∃ v, g_f.global.rd (outBase + 4 * r) = some ⟨.w32, v⟩ ∧
        ∀ u, (varOut r).evalVal (fun _ => none) M₀ = some u → Val.Agree .w32 u v) ∧
      (∃ v, g_f.global.rd (outBase2 + 4 * r) = some ⟨.w32, v⟩ ∧
        ∀ u, (meanOut r).evalVal (fun _ => none) M₀ = some u → Val.Agree .w32 u v)) ∧
    (∀ a : Nat, (a + 8 ≤ outBase ∨ outBase + 8 + 8 ≤ a) → (a + 8 ≤ outBase2 ∨ outBase2 + 8 + 8 ≤ a) →
      g_f.global.rd a = M₀.rd a) := by
  obtain ⟨hv, hfr⟩ := varmean128_f32_fixed_launch L hF M₀ hdisj hle8 hfit regs hrun hfin
  refine ⟨fun r hr => ?_, hfr⟩
  obtain ⟨⟨v, hrd, hag⟩, ⟨v', hrd', hag'⟩⟩ := hv r hr
  exact ⟨⟨v, hrd, fun u hu => hag u (by rw [varOut_eval hF M₀ (c0 hF) r hr]; exact hu)⟩,
    ⟨v', hrd', fun u hu => hag' u (by rw [meanOut_eval hF M₀ (c0 hF) r hr]; exact hu)⟩⟩

end Sol.VM

#print axioms Sol.VM.varmean128_f32_tree
