import Sol.Tc.Mma
open PtxSem.Semantics

/-! # A straight-line block of one warp, in lockstep

`blockRun` runs a list of instructions for the 32 lanes of the warp at thread `base`: a warp
collective by TensorLean's `performCollective`, any other instruction lane by lane by TensorLean's
thread step `exec`. The shared state is held fixed: the blocks this is used on only read shared memory
(through `ldmatrix`) and write registers, which `Sol.Tc.GemmStep` checks of its block.

This is a simplification of TensorLean's CTA semantics, where the lanes' own instructions interleave
in any order and a collective waits for all its lanes. For a block whose thread instructions touch
only their own registers, every interleaving reaches the same registers; proving that in the CTA
semantics is part of the grid-level work (a `CTAAuxSound` for these collectives), not done here. -/
namespace Sol.Tc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The thread a successful step leaves. -/
def Outcome.th? : Outcome 𝕜 → Option (Thread 𝕜)
  | .next th _ => some th
  | _ => none

/-- The warp's lanes, as the waiting list `performCollective` takes. -/
def waiters (base : Nat) (ths : Fin 32 → Thread 𝕜) (i : Instr) : List (Nat × Waiting 𝕜) :=
  (List.range 32).map fun l => (base + l, ⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, i, 0⟩)

/-- One instruction for the whole warp. -/
def lockStep (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (i : Instr) :
    Except String (Fin 32 → Thread 𝕜) :=
  if i.collective?.isSome then
    match performCollective L (waiters base ths i) sh with
    | .ok (r, _) => .ok fun l => (r.lookup (base + l.val)).getD (ths l)
    | .error e => .error e
  else
    if (List.finRange 32).all fun l => (Outcome.th? (exec L (base + l.val) i (ths l) sh)).isSome then
      .ok fun l => (Outcome.th? (exec L (base + l.val) i (ths l) sh)).getD (ths l)
    else .error "a lane did not step"

/-- A block of instructions for the whole warp. -/
def blockRun (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (is : List Instr) (ths : Fin 32 → Thread 𝕜) :
    Except String (Fin 32 → Thread 𝕜) :=
  is.foldlM (lockStep L base sh) ths

/-! ## One step, by kind -/

theorem lockStep_local (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (i : Instr)
    (hc : i.collective? = none) (f : Fin 32 → Thread 𝕜) (sh' : Fin 32 → CTAShared 𝕜)
    (h : ∀ l, exec L (base + l.val) i (ths l) sh = .next (f l) (sh' l)) :
    lockStep L base sh ths i = .ok f := by
  unfold lockStep
  simp only [hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h, Outcome.th?, Option.isSome_some,
    List.all_eq_true, implies_true, decide_true, Option.getD_some]

theorem waiters_eq (base : Nat) (ths : Fin 32 → Thread 𝕜) (i : Instr) :
    waiters base ths i = (List.range 32).map fun l =>
      (base + l, (⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, i, 0⟩ : Waiting 𝕜)) := rfl

theorem lookup_base (base : Nat) {β : Type} (g : Nat → β) (l : Fin 32) :
    ((List.range 32).map fun j => (base + j, g j)).lookup (base + l.val) = some (g l.val) := by
  have := Sol.ShflBfly.lookup_range_map (fun j => g j) 32 l.val l.isLt
  rw [← this]
  generalize List.range 32 = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.lookup]
    by_cases hj : l.val = j
    · subst hj; simp
    · have h1 : (base + l.val == base + j) = false := by simp; omega
      have h2 : (l.val == j) = false := by simp [hj]
      rw [h1, h2]
      exact ih

theorem lockStep_coll (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (i : Instr)
    (hc : i.collective?.isSome) (g : Nat → Thread 𝕜) (sh' : CTAShared 𝕜)
    (h : performCollective L (waiters base ths i) sh = .ok (((List.range 32).map fun l => (base + l, g l)), sh')) :
    lockStep L base sh ths i = .ok fun l => g l.val := by
  unfold lockStep
  simp only [hc, ↓reduceIte, h]
  congr 1
  funext l
  rw [lookup_base]
  rfl

/-! ## The thread step on the block's instruction kinds -/

theorem exec_ibin (L : Launch 𝕜) (tid : Nat) (op : IBin) (t : ITy) (dst : Reg (.bits t.width))
    (a b : Operand (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y r : ℤ)
    (ha : th.eval a = .int x) (hb : th.eval b = .int y) (hr : op.eval t (t.read x) (t.read y) = some r) :
    exec L tid (.ibin op t dst a b) th sh = .next (th.setInt dst r).next sh := by
  simp only [exec, ha, hb, withIntOr, Val.bits?, withSome, hr]

theorem exec_shr (L : Launch 𝕜) (tid : Nat) (t : ITy) (dst : Reg (.bits t.width))
    (a : Operand (.bits t.width)) (n : Operand B32) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x k : ℤ)
    (ha : th.eval a = .int x) (hn : th.eval n = .int k) :
    exec L tid (.shr t dst a n) th sh = .next (th.setInt dst (t.read x / 2 ^ (min k.toNat t.width.bits))).next sh := by
  simp only [exec, ha, hn, withIntOr, Val.bits?, withInt, Thread.int?]

theorem exec_fadd_f32 (L : Launch 𝕜) (tid : Nat) (m : FMods) (hm : m.sat = false) (dst : Reg B32)
    (a b : Operand B32) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y : 𝕜)
    (ha : th.eval a = .num .fp32 (x : ExtReal 𝕜)) (hb : th.eval b = .num .fp32 (y : ExtReal 𝕜)) :
    exec L tid (.fbin .add m .f32 dst a b) th sh = .next (th.set dst (.num .fp32 ((x + y : 𝕜) : ExtReal 𝕜))).next sh := by
  simp only [exec, ha, hb, FP.elem, FP.exactLanes, withSome, hm]
  rfl

/-! ## One step, in a form a rewrite can apply

Each lemma gives the warp's next state as a function of its current one, through the readers `ival`,
`fval` and `elemR`, so that a chain of rewrites runs a block without naming its intermediate states. -/

/-- An integer value's integer (0 for anything else). -/
def ival : Val 𝕜 → ℤ
  | .int z => z
  | _ => 0

/-- A finite float value's real (0 for anything else). -/
def fval : Val 𝕜 → 𝕜
  | .num _ v => (ExtReal.toReal? v).getD 0
  | _ => 0

/-- A finite element's real (0 for anything else). -/
def elemR (o : Option (ExtReal 𝕜)) : 𝕜 := ((o.bind ExtReal.toReal?)).getD 0

@[simp] theorem ival_int (z : ℤ) : ival (.int z : Val 𝕜) = z := rfl
@[simp] theorem fval_num (f : Spec.Numerics.FloatFormat) (x : 𝕜) : fval (.num f (x : ExtReal 𝕜)) = x := rfl
@[simp] theorem elemR_some (x : 𝕜) : elemR (some (x : ExtReal 𝕜)) = x := rfl

theorem lockStep_ibinT (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (op : IBin) (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width))
    (ha : ∀ l, (ths l).eval a = .int (ival ((ths l).eval a)))
    (hb : ∀ l, (ths l).eval b = .int (ival ((ths l).eval b)))
    (hr : ∀ l, (op.eval t (t.read (ival ((ths l).eval a))) (t.read (ival ((ths l).eval b)))).isSome = true) :
    lockStep L base sh ths (.ibin op t dst a b) = .ok fun l =>
      ((ths l).setInt dst ((op.eval t (t.read (ival ((ths l).eval a))) (t.read (ival ((ths l).eval b)))).getD 0)).next := by
  apply lockStep_local L base sh ths _ rfl _ (fun _ => sh)
  intro l
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp (hr l)
  rw [exec_ibin L _ op t dst a b (ths l) sh _ _ r (ha l) (hb l) hr', hr']
  rfl

theorem lockStep_shrT (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width)) (n : Operand B32)
    (ha : ∀ l, (ths l).eval a = .int (ival ((ths l).eval a)))
    (hn : ∀ l, (ths l).eval n = .int (ival ((ths l).eval n))) :
    lockStep L base sh ths (.shr t dst a n) = .ok fun l =>
      ((ths l).setInt dst (t.read (ival ((ths l).eval a)) /
        2 ^ (min (ival ((ths l).eval n)).toNat t.width.bits))).next := by
  apply lockStep_local L base sh ths _ rfl _ (fun _ => sh)
  intro l
  exact exec_shr L _ t dst a n (ths l) sh _ _ (ha l) (hn l)

theorem lockStep_faddT (L : Launch 𝕜) (base : Nat) (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜)
    (m : FMods) (hm : m.sat = false) (dst : Reg B32) (a b : Operand B32)
    (ha : ∀ l, (ths l).eval a = .num .fp32 ((fval ((ths l).eval a) : 𝕜) : ExtReal 𝕜))
    (hb : ∀ l, (ths l).eval b = .num .fp32 ((fval ((ths l).eval b) : 𝕜) : ExtReal 𝕜)) :
    lockStep L base sh ths (.fbin .add m .f32 dst a b) = .ok fun l =>
      ((ths l).set dst (.num .fp32 ((fval ((ths l).eval a) + fval ((ths l).eval b) : 𝕜) : ExtReal 𝕜))).next := by
  apply lockStep_local L base sh ths _ rfl _ (fun _ => sh)
  intro l
  exact exec_fadd_f32 L _ m hm dst a b (ths l) sh _ _ (ha l) (hb l)

/-- The waiting thread of lane `l` (`l < 32`). -/
theorem waiters_th (ths : Fin 32 → Thread 𝕜) (l : Nat) (hl : l < 32) :
    (if h : l < 32 then ths ⟨l, h⟩ else ths 0) = ths ⟨l, hl⟩ := dif_pos hl

/-- Lane `j`'s row address of an `ldmatrix` (`0` if its operand is not an integer). -/
def rowAddr (ths : Fin 32 → Thread 𝕜) (a : Address B32) (j : Nat) : Nat :=
  if h : j < 32 then ((ths ⟨j, h⟩).addr? a).getD 0 else 0

/-- What lane `j`'s row holds at 16-bit column `c` (anything if not loadable). -/
def rowVal (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (a : Address B32) (j c : Nat) : Val 𝕜 :=
  (sh.shared.load (rowAddr ths a j + 2 * c) .w16).getD (.int 0)

theorem lockStep_ldmatrixT (L : Launch 𝕜) (hL : L.clustered = false) (base : Nat) (hb : base % 32 = 0)
    (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (ds : List (Reg B32)) (hlen : ds.length = 4) (a : Address B32)
    (hq : ∀ l : Fin 32, ((ths l).addr? a).isSome = true)
    (hal : ∀ j, j < 32 → rowAddr ths a j % 16 = 0)
    (hmb : ∀ j, j < 32 → sh.mbarIn (rowAddr ths a j) 16 = false)
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → (sh.shared.load (rowAddr ths a j + 2 * c) .w16).isSome = true) :
    lockStep L base sh ths (.ldmatrix false ds a) = .ok fun l =>
      setAll (ths l) ds ((List.range 4).map (ldx4Val (rowVal sh ths a) l.val)) := by
  have hc : (Instr.ldmatrix false ds a).collective?.isSome = true := rfl
  have := ldmatrix_x4_perform L sh base hb (fun l => ⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, .ldmatrix false ds a, 0⟩)
    (fun _ => ds) (fun _ => a) (fun _ => rfl) (fun _ => hlen) (fun j => rowAddr ths a j) (fun j => rowAddr ths a j)
    (rowVal sh ths a)
    (fun j hj => by
      simp only [waiters_th ths j hj, rowAddr, dif_pos hj]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hq ⟨j, hj⟩)
      rw [hx]; rfl)
    (fun j _ => by simp [Launch.sharedCell, hL])
    hal hmb
    (fun j hj c hc => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hv j hj c hc)
      simp only [rowVal, hx, Option.getD_some])
  rw [lockStep_coll L base sh ths _ hc _ sh this]
  congr 1
  funext l
  simp [waiters_th ths l.val l.isLt]

/-- Lane `l`'s A element `i` of an mma (its real; 0 if not a finite bf16). -/
def aElem (ths : Fin 32 → Thread 𝕜) (a : List (Reg B32)) (l i : Nat) : 𝕜 :=
  if h : l < 32 then elemR ((a[i / 2]?).bind fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1)) ((ths ⟨l, h⟩).regs.get r))
  else 0

/-- Lane `l`'s accumulator `i` of an mma (its real; 0 if not a finite f32). -/
def cElem (ths : Fin 32 → Thread 𝕜) (c : List (Reg B32)) (l i : Nat) : 𝕜 :=
  if h : l < 32 then elemR ((c[i]?).bind fun r => FP.ofVal .fp32 ((ths ⟨l, h⟩).regs.get r)) else 0

theorem lockStep_mmaT (L : Launch 𝕜) (base : Nat) (hb : base % 32 = 0)
    (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (d a b c : List (Reg B32)) (hd : d.length = 4)
    (hA : ∀ l : Fin 32, ∀ i, i < 8 → ((a[i / 2]?).bind fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1))
      ((ths l).regs.get r)) = some ((aElem ths a l.val i : 𝕜) : ExtReal 𝕜))
    (hB : ∀ l : Fin 32, ∀ i, i < 4 → ((b[i / 2]?).bind fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1))
      ((ths l).regs.get r)) = some ((aElem ths b l.val i : 𝕜) : ExtReal 𝕜))
    (hC : ∀ l : Fin 32, ∀ i, i < 4 → ((c[i]?).bind fun r => FP.ofVal .fp32
      ((ths l).regs.get r)) = some ((cElem ths c l.val i : 𝕜) : ExtReal 𝕜)) :
    lockStep L base sh ths (.mmaSync .m16n8k16 .bf16 d a b c false) = .ok fun l =>
      (d.zip ((List.range 4).map fun i =>
        (Val.num .fp32 (↑(mmaAcc (aElem ths a) (aElem ths b) (cElem ths c) l.val i) : ExtReal 𝕜) : Val 𝕜))).foldl
          (fun th x => th.set x.1 x.2) (ths l) := by
  have hc : (Instr.mmaSync .m16n8k16 .bf16 d a b c false).collective?.isSome = true := rfl
  have := mma_perform L sh base hb (fun l => ⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, .mmaSync .m16n8k16 .bf16 d a b c false, 0⟩)
    (fun _ => d) (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => rfl)
    (aElem ths a) (aElem ths b) (cElem ths c)
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hA ⟨l, hl⟩ i hi)
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hB ⟨l, hl⟩ i hi)
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hC ⟨l, hl⟩ i hi)
    (fun _ => hd)
  rw [lockStep_coll L base sh ths _ hc _ sh this]
  congr 1
  funext l
  simp [waiters_th ths l.val l.isLt]

/-! ## Collective steps with the values named

The same two collectives, with the lanes' row addresses and the values they read (`ldmatrix`), or the
fragment elements (`mma`), given as functions: a proof supplies them in the form its spec uses and
discharges the hypotheses lane by lane. -/

theorem lockStep_ldmatrixP (L : Launch 𝕜) (hL : L.clustered = false) (base : Nat) (hb : base % 32 = 0)
    (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (ds : List (Reg B32)) (hlen : ds.length = 4) (a : Address B32)
    (P : Nat → Nat) (V : Nat → Nat → Val 𝕜)
    (hq : ∀ l : Fin 32, (ths l).addr? a = some (P l.val))
    (hal : ∀ j, j < 32 → P j % 16 = 0)
    (hmb : ∀ j, j < 32 → sh.mbarIn (P j) 16 = false)
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → sh.shared.load (P j + 2 * c) .w16 = some (V j c)) :
    lockStep L base sh ths (.ldmatrix false ds a) = .ok fun l =>
      setAll (ths l) ds ((List.range 4).map (ldx4Val V l.val)) := by
  have hc : (Instr.ldmatrix false ds a).collective?.isSome = true := rfl
  have := ldmatrix_x4_perform L sh base hb (fun l => ⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, .ldmatrix false ds a, 0⟩)
    (fun _ => ds) (fun _ => a) (fun _ => rfl) (fun _ => hlen) P P V
    (fun j hj => by simp only [waiters_th ths j hj]; exact hq ⟨j, hj⟩)
    (fun j _ => by simp [Launch.sharedCell, hL])
    hal hmb hv
  rw [lockStep_coll L base sh ths _ hc _ sh this]
  congr 1
  funext l
  simp [waiters_th ths l.val l.isLt]

theorem lockStep_mmaX (L : Launch 𝕜) (base : Nat) (hb : base % 32 = 0)
    (sh : CTAShared 𝕜) (ths : Fin 32 → Thread 𝕜) (d a b c : List (Reg B32)) (hd : d.length = 4)
    (xa xb xc : Nat → Nat → 𝕜)
    (hA : ∀ l : Fin 32, ∀ i, i < 8 → ((a[i / 2]?).bind fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1))
      ((ths l).regs.get r)) = some ((xa l.val i : 𝕜) : ExtReal 𝕜))
    (hB : ∀ l : Fin 32, ∀ i, i < 4 → ((b[i / 2]?).bind fun r => Tc.elemOfCell .bf16 (decide (i % 2 = 1))
      ((ths l).regs.get r)) = some ((xb l.val i : 𝕜) : ExtReal 𝕜))
    (hC : ∀ l : Fin 32, ∀ i, i < 4 → ((c[i]?).bind fun r => FP.ofVal .fp32
      ((ths l).regs.get r)) = some ((xc l.val i : 𝕜) : ExtReal 𝕜)) :
    lockStep L base sh ths (.mmaSync .m16n8k16 .bf16 d a b c false) = .ok fun l =>
      (d.zip ((List.range 4).map fun i =>
        (Val.num .fp32 (↑(mmaAcc xa xb xc l.val i) : ExtReal 𝕜) : Val 𝕜))).foldl
          (fun th x => th.set x.1 x.2) (ths l) := by
  have hc : (Instr.mmaSync .m16n8k16 .bf16 d a b c false).collective?.isSome = true := rfl
  have := mma_perform L sh base hb (fun l => ⟨if h : l < 32 then ths ⟨l, h⟩ else ths 0, .mmaSync .m16n8k16 .bf16 d a b c false, 0⟩)
    (fun _ => d) (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => rfl) xa xb xc
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hA ⟨l, hl⟩ i hi)
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hB ⟨l, hl⟩ i hi)
    (fun l hl i hi => by simp only [waiters_th ths l hl]; exact hC ⟨l, hl⟩ i hi)
    (fun _ => hd)
  rw [lockStep_coll L base sh ths _ hc _ sh this]
  congr 1
  funext l
  simp [waiters_th ths l.val l.isLt]

/-! ## Register reads through the steps -/

@[simp] theorem eval_reg {w : Width} (th : Thread 𝕜) (r : Reg (.bits w)) : th.eval (.reg r) = th.regs.get r := rfl
@[simp] theorem eval_imm32 (th : Thread 𝕜) (z : ℤ) : th.eval (.imm z : Operand B32) = .int (z % 2 ^ 32) := rfl
@[simp] theorem regs_next (th : Thread 𝕜) : th.next.regs = th.regs := rfl
@[simp] theorem regs_set32 (th : Thread 𝕜) (r : Reg B32) (v : Val 𝕜) : (th.set r v).regs = th.regs.set r v := rfl
@[simp] theorem setInt32 (th : Thread 𝕜) (r : Reg B32) (z : ℤ) : th.setInt r z = th.set r (.int (z % 2 ^ 32)) := rfl
@[simp] theorem get_set32 (rf : RegFile 𝕜) (r r' : Reg B32) (v : Val 𝕜) :
    (rf.set r v).get r' = if r'.idx = r.idx then v else rf.get r' := by
  simp only [RegFile.set, RegFile.get, upd]
@[simp] theorem addr_reg32 (th : Thread 𝕜) (r : Reg B32) (off : ℤ) :
    th.addr? (.reg r off : Address B32) = (th.int? (.reg r)).map fun z => ((z + off) % 2 ^ 32).toNat := rfl
@[simp] theorem setAll_regs (th : Thread 𝕜) (ds : List (Reg B32)) (vs : List (Val 𝕜)) :
    (setAll th ds vs).regs = (ds.zip vs).foldl (fun rf x => rf.set x.1 x.2) th.regs := by
  unfold setAll
  generalize ds.zip vs = xs
  induction xs generalizing th with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih]; rfl
@[simp] theorem foldl_set_regs (th : Thread 𝕜) (xs : List (Reg B32 × Val 𝕜)) :
    (xs.foldl (fun th x => th.set x.1 x.2) th).regs = xs.foldl (fun rf x => rf.set x.1 x.2) th.regs := by
  induction xs generalizing th with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih]; rfl

end Sol.Tc
