import Sol.VMFinal
import Sol.VMTpl
import Sol.FoldC3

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
open Sol.RowSum (foldC3 foldC3_eval)
open Sol.VMTpl

namespace Sol.VM
open Sol.Red128.Kernel (bflySrc findOwn findPull findOwn_mem findPull_mem lt256 ceT_sound2 envR2)

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Filling templates with four-value states -/

def ap (tpl : Nat → SymTerm) (a b : Nat → SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 4 then a i else if i < 8 then b (i - 4) else .unknown) (tpl k)

def upd (s : Nat → SymTerm) (x : SymTerm) (k : Nat) : SymTerm :=
  Sol.fill (fun i => if i < 4 then s i else if i = 4 then x else .unknown) (updT k)

theorem closedT_tpl {t : Nat → SymTerm} (h0 : Sol.closedT (t 0) = true) (h1 : Sol.closedT (t 1) = true)
    (h2 : Sol.closedT (t 2) = true) (h3 : ∀ k, 3 ≤ k → t k = t 3) (h3' : Sol.closedT (t 3) = true) :
    ∀ k, Sol.closedT (t k) = true
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | k + 3 => by rw [h3 (k + 3) (by omega)]; exact h3'

theorem cl_mrg1 : ∀ k, Sol.closedT (mrg1 k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_mrg2 : ∀ k, Sol.closedT (mrg2 k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_bfly : ∀ k, Sol.closedT (bfly k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_post : ∀ k, Sol.closedT (post k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_bfly0 : ∀ k, Sol.closedT (bfly0 k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_upd : ∀ k, Sol.closedT (updT k) = true := closedT_tpl (by decide) (by decide) (by decide)
  (fun k hk => by match k, hk with | k + 3, _ => rfl) (by decide)
theorem cl_out : Sol.closedT outT = true := by decide
theorem cl_outM : Sol.closedT outM = true := by decide

theorem ap_eval {tpl : Nat → SymTerm} (htpl : ∀ k, Sol.closedT (tpl k) = true)
    {e₁ e₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜) {a b a' b' : Nat → SymTerm}
    (ha : ∀ i, i < 4 → (a i).evalVal e₁ M₀ = (a' i).evalVal e₂ M₀)
    (hb : ∀ i, i < 4 → (b i).evalVal e₁ M₀ = (b' i).evalVal e₂ M₀) (k : Nat) :
    (ap tpl a b k).evalVal e₁ M₀ = (ap tpl a' b' k).evalVal e₂ M₀ := by
  unfold ap
  refine Sol.fill_congr M₀ (fun i => ?_) _ (htpl k)
  by_cases h3 : i < 4
  · simp only [if_pos h3]; exact ha i h3
  · by_cases h6 : i < 8
    · simp only [if_neg h3, if_pos h6]; exact hb (i - 4) (by omega)
    · simp [if_neg h3, if_neg h6, SymTerm.evalVal]

theorem ap_closed {tpl : Nat → SymTerm} (htpl : ∀ k, Sol.closedT (tpl k) = true) {a b : Nat → SymTerm}
    (ha : ∀ i, Sol.closedT0 (a i) = true) (hb : ∀ i, Sol.closedT0 (b i) = true) (k : Nat) :
    Sol.closedT0 (ap tpl a b k) = true :=
  Sol.fill_closed (fun i => by
    by_cases h3 : i < 4
    · simp only [if_pos h3]; exact ha i
    · by_cases h6 : i < 8
      · simp only [if_neg h3, if_pos h6]; exact hb _
      · simp only [if_neg h3, if_neg h6]; rfl) _ (htpl k)

/-! ## The specification: terms with no variables -/

/-- Element `c` of row `r` (row-major fp32 at byte 4096, rows of 1024). -/
def xel (r c : Nat) : SymTerm :=
  .app1 (if c % 2 = 0 then .lo .b64 else .hi .b64) (.app1 (.initCell .w64) (.const ((4096 + 4096 * r + 8 * (c / 2) : Nat) : ℤ)))

def init (_ : Nat) : SymTerm := .const 0

/-- Lane `j`'s state after its loop and the merge of its four accumulators. -/
def specP (j : Nat) : Nat → SymTerm :=
  let r := j / 128
  let l := j % 128
  let acc (k : Nat) := upd (upd init (xel r (4 * l + k))) (xel r (512 + 4 * l + k))
  ap mrg2 (ap mrg1 (acc 0) (acc 2)) (ap mrg1 (acc 1) (acc 3))

/-- The template of butterfly `s` before the barrier. -/
def cT (s : Nat) : Nat → SymTerm := if s = 0 then bfly0 else bfly

theorem cl_cT (s : Nat) : ∀ k, Sol.closedT (cT s k) = true := by
  unfold cT; split
  · exact cl_bfly0
  · exact cl_bfly

/-- Lane `j`'s state after `s` butterflies. -/
def TT : Nat → Nat → Nat → SymTerm
  | 0, j, k => specP j k
  | s + 1, j, k => ap (cT s) (TT s j) (TT s (bflySrc (2 ^ s) j)) k

def ldSrc (t : Nat) : Nat := 32 * (4 * (t / 128) + t % 4)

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

theorem xel_closed (r c : Nat) : Sol.closedT0 (xel r c) = true := by unfold xel; split <;> rfl

theorem upd_closed {s : Nat → SymTerm} (hs : ∀ i, Sol.closedT0 (s i) = true) {x : SymTerm}
    (hx : Sol.closedT0 x = true) (k : Nat) : Sol.closedT0 (upd s x k) = true :=
  Sol.fill_closed (fun i => by
    by_cases h3 : i < 4
    · simp only [if_pos h3]; exact hs i
    · by_cases h4 : i = 4
      · simp only [if_neg h3, if_pos h4]; exact hx
      · simp only [if_neg h3, if_neg h4]; rfl) _ (cl_upd k)

theorem specP_closed (j k : Nat) : Sol.closedT0 (specP j k) = true := by
  unfold specP
  have hacc : ∀ k' i, Sol.closedT0 (upd (upd init (xel (j / 128) (4 * (j % 128) + k')))
      (xel (j / 128) (512 + 4 * (j % 128) + k')) i) = true := fun k' i =>
    upd_closed (upd_closed (fun _ => rfl) (xel_closed _ _)) (xel_closed _ _) i
  exact ap_closed cl_mrg2 (ap_closed cl_mrg1 (hacc 0) (hacc 2)) (ap_closed cl_mrg1 (hacc 1) (hacc 3)) k

theorem TT_closed : ∀ s j k, Sol.closedT0 (TT s j k) = true
  | 0, j, k => specP_closed j k
  | s + 1, j, k => ap_closed (cl_cT s) (TT_closed s j) (TT_closed s _) k

/-! ## The kernel's terms, checked against the templates -/

def ownAt (x : Nat) : SymTerm := match findOwn (.warpValue x 1 0) K.stgs with | some (_, T) => T | none => .unknown

def stVal (k : Nat) : SymTerm := match findOwn (.warpValue (311 + k) 3 0) K.stgs with
  | some (_, T) => T | none => .unknown

def site (s : Nat) : Nat := 231 + 15 * s

/-- The kernel's state after `s` butterflies (`s = 5`: the stored state). -/
def Tk (s k : Nat) : SymTerm := if s < 5 then ownAt (site s + k) else stVal k

def vars (x : Nat) (i : Nat) : SymTerm := .var (.warpValue (x + i) 0 0)

def ldVar (k : Nat) : SymTerm := .var (.warpValue (322 + k) 2 0)

def pullHas (v : Var) (T : SymTerm) (sf : Nat → Nat) : Bool :=
  match findPull v K.stgs with
  | some (src, T') => symTermEq T' T && (List.range 256).all fun t => src t == sf t
  | none => false

/-- The kernel's last butterfly's inputs. -/
def kArgs (i : Nat) : SymTerm := if i < 4 then ownAt (341 + i) else if i < 8 then vars 341 (i - 4) else .unknown

set_option maxHeartbeats 0 in
theorem shape_ok :
    ((List.range 5).all fun s => (List.range 4).all fun k =>
      symTermEq (Tk (s + 1) k) (ap (cT s) (Tk s) (vars (site s)) k) &&
      pullHas (.warpValue (site s + k) 0 0) (Tk s k) (bflySrc (2 ^ s))) = true ∧
    ((List.range 4).all fun k =>
      pullHas (.warpValue (322 + k) 2 0) (stVal k) ldSrc &&
      symTermEq (ownAt (341 + k)) (ap post ldVar (vars 326) k) &&
      pullHas (.warpValue (326 + k) 0 0) (ldVar k) (bflySrc 1) &&
      pullHas (.warpValue (341 + k) 0 0) (ownAt (341 + k)) (bflySrc 2)) = true ∧
    symTermEq (K.out 0).val (Sol.fill kArgs outT) = true ∧
    symTermEq (K.out 1).val (Sol.fill kArgs outM) = true := by decide +kernel

attribute [local irreducible] Sol.Red128.Kernel.stgs

set_option maxHeartbeats 0 in
theorem specP_ok : ((List.range 256).all fun j => (List.range 4).all fun k =>
    Sol.AddConc.teq (foldC3 (K.ceT j) (ownAt (231 + k))) (specP j k)) = true := by decide +kernel

/-! ## Evaluation -/

theorem srcFin_val {src : Nat → Nat} {j : Fin E.ntid} (h : src j.val < 256) : (srcFin src j).val = src j.val := by
  unfold srcFin; rw [dif_pos (show src j.val < E.ntid from h)]

theorem pullHas_eval (hwf : stgWF K.stgs = true) {L : Launch 𝕜} (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    {v : Var} {T : SymTerm} {sf : Nat → Nat} (h : pullHas v T sf = true) (j : Fin E.ntid) (hsf : sf j.val < 256) :
    K.envR2 L M₀ c j v = T.evalVal (K.envR2 L M₀ c ⟨sf j.val, hsf⟩) M₀ := by
  unfold pullHas at h
  split at h
  · rename_i src T' hf
    simp only [Bool.and_eq_true, symTermEq_iff, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hs⟩ := h
    rw [envR2, stgEnvs_pull M₀ hwf (findPull_mem hf), ← envR2]
    congr 2
    have hj := hs j.val (List.mem_range.mpr (lt256 j))
    exact Fin.ext (by rw [srcFin_val (by rw [hj]; exact hsf), hj])
  · cases h

theorem bfly_lt (k t : Nat) (hk : k < 32) (ht : t < 256) : bflySrc k t < 256 := by
  unfold bflySrc
  have : t % 32 ^^^ k < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
  omega

theorem ldSrc_lt (t : Nat) (ht : t < 256) : ldSrc t < 256 := by unfold ldSrc; omega

theorem all3 {p : Nat → Bool} (h : (List.range 4).all p = true) {k : Nat} (hk : k < 4) : p k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem Tk_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) :
    ∀ s, s ≤ 5 → ∀ (j : Fin E.ntid) k, k < 4 →
      (Tk s k).evalVal (K.envR2 L M₀ c j) M₀ = (TT s j.val k).evalVal (fun _ => none) M₀
  | 0, _, j, k, hk => by
    obtain ⟨hwf, hv, hb, -⟩ := stgs_ok
    have hce := ceT_sound2 hwf hv hb hF.toK M₀ c j
    have h := all3 (List.all_eq_true.mp specP_ok j.val (List.mem_range.mpr (lt256 j))) hk
    show (ownAt (site 0 + k)).evalVal _ M₀ = _
    simp only [site, Nat.mul_zero, Nat.add_zero, TT]
    rw [← foldC3_eval hce, Sol.AddConc.eq_of_teq h]
    exact Sol.closed_env M₀ _ (specP_closed _ _)
  | s + 1, hs, j, k, hk => by
    obtain ⟨hwf, -⟩ := stgs_ok
    have hsh := List.all_eq_true.mp shape_ok.1 s (List.mem_range.mpr (by omega))
    have hk' := all3 hsh hk
    simp only [Bool.and_eq_true, symTermEq_iff] at hk'
    rw [hk'.1, TT]
    refine ap_eval (cl_cT s) M₀ (fun i hi => Tk_eval hF M₀ c s (by omega) j i hi) (fun i hi => ?_) k
    have hp := all3 hsh hi
    simp only [Bool.and_eq_true] at hp
    replace hp := hp.2
    have hlt := bfly_lt (2 ^ s) j.val (Nat.pow_lt_pow_right (by omega) (by omega : s < 5) |>.trans_le (by norm_num)) (lt256 j)
    show K.envR2 L M₀ c j (.warpValue (site s + i) 0 0) = _
    rw [pullHas_eval hwf M₀ c hp j hlt, Tk_eval hF M₀ c s (by omega) _ i hi]

theorem Uk1_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (j : Fin E.ntid) (k : Nat) (hk : k < 4) :
    (ownAt (341 + k)).evalVal (K.envR2 L M₀ c j) M₀ = (UU1 j.val k).evalVal (fun _ => none) M₀ := by
  obtain ⟨hwf, -⟩ := stgs_ok
  have hld : ∀ (j : Fin E.ntid) i, i < 4 →
      (ldVar i).evalVal (K.envR2 L M₀ c j) M₀ = (TT 5 (ldSrc j.val) i).evalVal (fun _ => none) M₀ := by
    intro j i hi
    have h := all3 shape_ok.2.1 hi
    simp only [Bool.and_eq_true] at h
    show K.envR2 L M₀ c j (.warpValue (322 + i) 2 0) = _
    rw [pullHas_eval hwf M₀ c h.1.1.1 j (ldSrc_lt _ (lt256 j))]
    exact Tk_eval hF M₀ c 5 le_rfl _ i hi
  have h := all3 shape_ok.2.1 hk
  simp only [Bool.and_eq_true, symTermEq_iff] at h
  rw [h.1.1.2]
  unfold UU1
  refine ap_eval cl_post M₀ (fun i hi => hld j i hi) (fun i hi => ?_) k
  have hp := all3 shape_ok.2.1 hi
  simp only [Bool.and_eq_true] at hp
  replace hp := hp.1.2
  have hlt := bfly_lt 1 j.val (by omega) (lt256 j)
  show K.envR2 L M₀ c j (.warpValue (326 + i) 0 0) = _
  rw [pullHas_eval hwf M₀ c hp j hlt, hld _ i hi]

theorem args_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (r : Nat) (hr : r < 2) (i : Nat) :
    (kArgs i).evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ =
      (lastArgs r i).evalVal (fun _ => none) M₀ := by
  obtain ⟨hwf, -⟩ := stgs_ok
  unfold kArgs lastArgs
  by_cases h3 : i < 4
  · simp only [if_pos h3]; exact Uk1_eval hF M₀ c _ i h3
  · by_cases h6 : i < 8
    · simp only [if_neg h3, if_pos h6]
      have hp := all3 shape_ok.2.1 (k := i - 4) (by omega)
      simp only [Bool.and_eq_true] at hp
      replace hp := hp.2
      have hb : bflySrc 2 (128 * r) = 128 * r + 2 := by
        unfold bflySrc; rw [show 128 * r % 32 = 0 by omega]; simp; omega
      show K.envR2 L M₀ c _ (.warpValue (341 + (i - 4)) 0 0) = _
      rw [pullHas_eval hwf M₀ c hp _ (by rw [hb]; show _ < 256; omega)]
      have := Uk1_eval hF M₀ c ⟨bflySrc 2 (128 * r), by rw [hb]; show _ < 256; omega⟩ (i - 4) (by omega)
      simp only [hb] at this ⊢
      exact this
    · simp [if_neg h3, if_neg h6, SymTerm.evalVal]

theorem outA_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (r : Nat) (hr : r < 2) :
    (K.out 0).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (varOut r).evalVal (fun _ => none) M₀ := by
  rw [symTermEq_iff _ _ |>.mp shape_ok.2.2.1]
  exact Sol.fill_congr M₀ (fun i => args_eval hF M₀ c r hr i) _ cl_out

theorem outB_eval {L : Launch 𝕜} (hF : FixedLaunch L) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (r : Nat) (hr : r < 2) :
    (K.out 1).val.evalVal (K.envR2 L M₀ c ⟨128 * r, by show _ < 256; omega⟩) M₀ = (meanOut r).evalVal (fun _ => none) M₀ := by
  rw [symTermEq_iff _ _ |>.mp shape_ok.2.2.2]
  exact Sol.fill_congr M₀ (fun i => args_eval hF M₀ c r hr i) _ cl_outM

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
  exact ⟨⟨v, hrd, fun u hu => hag u (by rw [outA_eval hF M₀ (c0 hF) r hr]; exact hu)⟩,
    ⟨v', hrd', fun u hu => hag' u (by rw [outB_eval hF M₀ (c0 hF) r hr]; exact hu)⟩⟩

end Sol.VM

#print axioms Sol.VM.varmean128_f32_tree
