import Sol.Tc.GemmSpec
import Sol.Tc.GemmBlock
open PtxSem.Semantics

/-! # A symbolic run of a k-step block, for any warp and stage

`run` walks a block once over a table that says what each register holds in every lane (`SV`), and
`run_sound` turns a run that ends with a table into a run of the block by TensorLean's semantics
(`blockRun`) that ends with registers holding what the table says. The table's entries take the warp
`w` and the stage `s` as arguments, and the two places where their values matter are finite checks over
all 4 warps, 3 stages and 32 lanes: a row address the block computes is the swizzled address of a row
of a tile (`rowOK`, run at each `ldmatrix`), and the elements a lane reads from such rows are the ISA's
fragment elements (`elem_ok`, once). -/
namespace Sol.Tc.Gemm

/-- An integer register's value as a term over the lane's row addresses, computed by the semantics' own
integer operations. -/
inductive IT
  | adr (b : Bool)
  | imm (z : ℤ)
  | bin (op : IBin) (t : Basic) (x y : IT)
  | shr (t : Basic) (x n : IT)
  deriving DecidableEq

/-- Lane `l`'s row address before the k-step offset: A's (`b = false`) or B's. -/
def rowAdr (b : Bool) (w s l : Nat) : Nat := if b then bAddr w s l else aAddr w s l

def IT.eval (w s l : Nat) : IT → ℤ
  | .adr b => rowAdr b w s l
  | .imm z => z % 2 ^ 32
  | .bin op t x y =>
    ((op.eval ⟨t, .w32⟩ (ITy.read ⟨t, .w32⟩ (x.eval w s l)) (ITy.read ⟨t, .w32⟩ (y.eval w s l))).getD 0) % 2 ^ 32
  | .shr t x n => (ITy.read ⟨t, .w32⟩ (x.eval w s l) / 2 ^ (min (n.eval w s l).toNat 32)) % 2 ^ 32

/-- What a register holds: an integer; matrix `m` of an `ldmatrix` of k-step `k`'s rows, half `i` of
A's or B's tile; accumulator `e` of the `mma` of A fragment `i` and B fragment `j` at k-step `k`; C's
element at that place plus the products of the k-steps `ks`; or a float zero. -/
inductive SV
  | int (t : IT)
  | frag (b : Bool) (k i m : Nat)
  | prod (k i j e : Nat)
  | acc (i j e : Nat) (ks : List Nat)
  | zero
  deriving DecidableEq

/-- The shared address of stage `s`'s tile of A or `Bᵀ`. -/
def base (b : Bool) (s : Nat) : Nat := if b then 24576 + 8192 * s else 8192 * s

/-- The shared address of the row lane `j` names in an `ldmatrix` of k-step `k`, half `i`. -/
def row (w s : Nat) (b : Bool) (k i j : Nat) : Nat := swz (rowAdr b w s j + 32 * k) + 4096 * i

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Lane `l`'s register value `v` is what the table entry says. -/
def SV.Good (A Bt C : Nat → Nat → 𝕜) (w s l : Nat) : SV → Val 𝕜 → Prop
  | .int t, v => v = .int (t.eval w s l)
  | .frag b k i m, v => v = ldx4Val (tileV (if b then Bt else A) (base b s) (row w s b k i)) l m
  | .prod k i j e, v => v = .num .fp32
      ((kstepSum A Bt k (rowOf w i (MmaShape.cAt l e).1) (colOf w j (MmaShape.cAt l e).2) : 𝕜) : ExtReal 𝕜)
  | .acc i j e ks, v => v = .num .fp32 ((ks.foldl
      (fun c k => c + kstepSum A Bt k (rowOf w i (MmaShape.cAt l e).1) (colOf w j (MmaShape.cAt l e).2))
      (C (rowOf w i (MmaShape.cAt l e).1) (colOf w j (MmaShape.cAt l e).2)) : 𝕜) : ExtReal 𝕜)
  | .zero, v => FP.ofVal .fp32 v = some ((0 : 𝕜) : ExtReal 𝕜)

/-- The table: the newest entry of a register is what it holds. -/
abbrev Tab := List (Nat × SV)

def Holds (A Bt C : Nat → Nat → 𝕜) (w s : Nat) (E : Tab) (ths : Fin 32 → Thread 𝕜) : Prop :=
  ∀ r v, E.lookup r = some v → ∀ l : Fin 32, v.Good A Bt C w s l.val ((ths l).regs.get (⟨r⟩ : Reg B32))
end

/-! ## The run -/

/-- An operation the block's address arithmetic uses. -/
def okOp (op : IBin) : Bool := op = .add || op = .and || op = .xor

def opnd (E : Tab) : Operand B32 → Option IT
  | .reg r => match E.lookup r.idx with
    | some (.int t) => some t
    | _ => none
  | .imm z => some (.imm z)
  | _ => none

/-- `t + off` is the address of a row of k-step `k`, half `i`, in every warp, stage and lane. -/
def rowOK (t : IT) (off : ℤ) (p : Bool × Nat × Nat) : Bool :=
  (List.range 4).all fun w => (List.range 3).all fun s => (List.range 32).all fun l =>
    ((t.eval w s l + off) % 2 ^ 32).toNat == row w s p.1 p.2.1 p.2.2 l

/-- The rows an `ldmatrix` of the kernel can name. -/
def rows : List (Bool × Nat × Nat) :=
  [false, true].flatMap fun b => (List.range 4).flatMap fun k => (List.range 2).map fun i => (b, k, i)

/-- One instruction: `none` if it is not one the block uses, or reads something the table can't name. -/
def step (E : Tab) : Instr → Option Tab
  | .ibin op ⟨t, .w32⟩ d x y =>
    match okOp op, opnd E x, opnd E y with
    | true, some a, some b => some ((d.idx, .int (.bin op t a b)) :: E)
    | _, _, _ => none
  | .shr ⟨t, .w32⟩ d x n =>
    match opnd E x, opnd E n with
    | some a, some b => some ((d.idx, .int (.shr t a b)) :: E)
    | _, _ => none
  | .ldmatrix false [d0, d1, d2, d3] (.reg r off) =>
    match E.lookup r.idx with
    | some (.int t) => (rows.find? (rowOK t off)).map fun (b, k, i) =>
        (d3.idx, .frag b k i 3) :: (d2.idx, .frag b k i 2) :: (d1.idx, .frag b k i 1) :: (d0.idx, .frag b k i 0) :: E
    | _ => none
  | .mmaSync .m16n8k16 .bf16 [d0, d1, d2, d3] [a0, a1, a2, a3] [b0, b1] [c0, c1, c2, c3] false =>
    match E.lookup a0.idx, E.lookup b0.idx with
    | some (.frag false k i 0), some (.frag true _ i' m) =>
      let j := m / 2
      if k < 4 ∧ i < 2 ∧ i' < 2 ∧ j < 2 ∧ E.lookup a1.idx = some (.frag false k i 1) ∧
          E.lookup a2.idx = some (.frag false k i 2) ∧ E.lookup a3.idx = some (.frag false k i 3) ∧
          E.lookup b0.idx = some (.frag true k i' (2 * j)) ∧ E.lookup b1.idx = some (.frag true k i' (2 * j + 1)) ∧
          E.lookup c0.idx = some .zero ∧ E.lookup c1.idx = some .zero ∧
          E.lookup c2.idx = some .zero ∧ E.lookup c3.idx = some .zero then
        let q := 2 * i' + j
        some ((d3.idx, .prod k i q 3) :: (d2.idx, .prod k i q 2) :: (d1.idx, .prod k i q 1) :: (d0.idx, .prod k i q 0) :: E)
      else none
    | _, _ => none
  | .fbin .add ⟨_, _, false, _, _⟩ .f32 d (.reg x) (.reg y) =>
    match E.lookup x.idx, E.lookup y.idx with
    | some (.acc i j e ks), some (.prod k i' j' e') | some (.prod k i' j' e'), some (.acc i j e ks) =>
      if i' = i ∧ j' = j ∧ e' = e then some ((d.idx, .acc i j e (ks ++ [k])) :: E) else none
    | _, _ => none
  | _ => none

def run (E : Tab) (is : List Instr) : Option Tab := is.foldlM step E

/-- `is` runs over the table `E` and leaves every entry of `F`. -/
def runsTo (E : Tab) (is : List Instr) (F : Tab) : Bool :=
  (run E is).any fun E' => F.all fun p => E'.lookup p.1 = some p.2

/-! ## The finite facts about rows and fragments -/

/-- Rows lie in their stage's tile, 16-byte aligned. -/
theorem row_facts : ∀ w < 4, ∀ s < 3, ∀ p ∈ rows, ∀ j < 32,
    row w s p.1 p.2.1 p.2.2 j % 16 = 0 ∧ base p.1 s ≤ row w s p.1 p.2.1 p.2.2 j ∧
      row w s p.1 p.2.1 p.2.2 j + 16 ≤ base p.1 s + 8192 := by decide +kernel

/-- The tile offset of 16-bit element `e` of matrix `m` (and the next) in lane `l`. -/
def elemAt (w s : Nat) (b : Bool) (k i m l e : Nat) : Nat :=
  swz (row w s b k i (8 * m + l / 4) + 2 * (2 * (l % 4) + e) - base b s)

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- Element `e` of A's fragment, read from the rows, is the ISA's: its row and column of the tile. -/
theorem fragA_ok : ∀ w < 4, ∀ s < 3, ∀ k < 4, ∀ i < 2, ∀ l < 32, ∀ m < 4, ∀ e < 2,
    elemAt w s false k i m l e / 128 = rowOf w i (MmaShape.aAt .m16n8k16 true l (2 * m + e)).1 ∧
    elemAt w s false k i m l e % 128 / 2 = 16 * k + (MmaShape.aAt .m16n8k16 true l (2 * m + e)).2 := by
  decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
theorem fragB_ok : ∀ w < 4, ∀ s < 3, ∀ k < 4, ∀ i < 2, ∀ l < 32, ∀ j < 2, ∀ m < 2, ∀ e < 2,
    elemAt w s true k i (2 * j + m) l e / 128 = colOf w (2 * i + j) (MmaShape.bAt .m16n8k16 true l (2 * m + e)).2 ∧
    elemAt w s true k i (2 * j + m) l e % 128 / 2 = 16 * k + (MmaShape.bAt .m16n8k16 true l (2 * m + e)).1 := by
  decide +kernel

/-! ## Soundness -/

section
set_option linter.unusedSectionVars false
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {A Bt C : Nat → Nat → 𝕜} {w s : Nat} {E : Tab} {ths ths' : Fin 32 → Thread 𝕜}

/-- A table whose entries hold, one by one, holds. -/
theorem Holds.of_forall (h : ∀ l : Fin 32, E.Forall fun p => p.2.Good A Bt C w s l.val ((ths l).regs.get (⟨p.1⟩ : Reg B32))) :
    Holds A Bt C w s E ths := fun r v hv l =>
  List.forall_iff_forall_mem.mp (h l) (r, v) (by
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp hv; simp)

/-- A register write adds its entry to the table. -/
theorem Holds.set {r : Reg B32} {v : SV} {f : Fin 32 → Val 𝕜} (h : Holds A Bt C w s E ths)
    (hf : ∀ l : Fin 32, v.Good A Bt C w s l.val (f l)) (hr : ∀ l, (ths' l).regs = (ths l).regs.set r (f l)) :
    Holds A Bt C w s ((r.idx, v) :: E) ths' := by
  intro q u hq l
  rw [hr, get_set32]
  by_cases hrq : q = r.idx
  · subst hrq; simp only [List.lookup_cons_self, Option.some.injEq] at hq; subst hq; simpa using hf l
  · rw [List.lookup_cons, show (q == r.idx) = false by simpa using hrq] at hq
    simpa [hrq] using h q u hq l

theorem Holds.set4 {d0 d1 d2 d3 : Reg B32} {v : Nat → SV} {f : Nat → Fin 32 → Val 𝕜} (h : Holds A Bt C w s E ths)
    (hf : ∀ m < 4, ∀ l : Fin 32, (v m).Good A Bt C w s l.val (f m l))
    (hr : ∀ l, (ths' l).regs = ((((ths l).regs.set d0 (f 0 l)).set d1 (f 1 l)).set d2 (f 2 l)).set d3 (f 3 l)) :
    Holds A Bt C w s ((d3.idx, v 3) :: (d2.idx, v 2) :: (d1.idx, v 1) :: (d0.idx, v 0) :: E) ths' :=
  let t (r : Reg B32) (m : Nat) (ths : Fin 32 → Thread 𝕜) : Fin 32 → Thread 𝕜 := fun l => (ths l).set r (f m l)
  have h0 := h.set (ths' := t d0 0 ths) (hf 0 (by decide)) fun _ => rfl
  have h1 := h0.set (ths' := t d1 1 (t d0 0 ths)) (hf 1 (by decide)) fun _ => rfl
  have h2 := h1.set (ths' := t d2 2 (t d1 1 (t d0 0 ths))) (hf 2 (by decide)) fun _ => rfl
  h2.set (hf 3 (by decide)) hr

theorem opnd_sound {x : Operand B32} {t : IT} (h : Holds A Bt C w s E ths) (hx : opnd E x = some t) (l : Fin 32) :
    (ths l).eval x = .int (t.eval w s l.val) := by
  unfold opnd at hx
  split at hx
  · split at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx
    subst hx; exact h _ _ ‹_› l
  · simp only [Option.some.injEq] at hx; subst hx; rfl
  · cases hx

/-- What a tile holds, at every even address of it. -/
def TileAt (sh : CTAShared 𝕜) (T : Nat → Nat → 𝕜) (b : Nat) : Prop :=
  ∀ p, b ≤ p → p < b + 8192 → p % 2 = 0 → sh.shared.load p .w16 =
    some (.num .bf16 (T (swz (p - b) / 128) (swz (p - b) % 128 / 2) : ExtReal 𝕜))

/-- What an `mma` reads in half `e` of matrix `m` of an `ldmatrix`. -/
theorem half_eq (T : Nat → Nat → 𝕜) (b : Bool) (k i m l e : Nat) (he : e < 2) :
    Tc.elemOfCell .bf16 (decide (e = 1)) (ldx4Val (tileV T (base b s) (row w s b k i)) l m) =
      some ((T (elemAt w s b k i m l e / 128) (elemAt w s b k i m l e % 128 / 2) : 𝕜) : ExtReal 𝕜) := by
  interval_cases e <;> rfl

variable {L : Launch 𝕜} {sh : CTAShared 𝕜} (hL : L.clustered = false) (hw : w < 4) (hs : s < 3)
  (HA : TileAt sh A (base false s)) (HB : TileAt sh Bt (base true s)) (HM : ∀ p, sh.mbar p = none)
include hL hw hs HA HB HM

theorem step_sound (h : Holds A Bt C w s E ths) {i : Instr} {E' : Tab} (hi : step E i = some E') :
    ∃ ths', lockStep L (32 * w) sh ths i = .ok ths' ∧ Holds A Bt C w s E' ths' := by
  have hb : 32 * w % 32 = 0 := by omega
  unfold step at hi
  split at hi
  · -- integer operation
    split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi
    subst hi
    rename_i op t d x y _ _ _ a b hop hx hy
    have ex := opnd_sound h hx
    have ey := opnd_sound h hy
    refine ⟨_, lockStep_ibinT L _ sh ths op ⟨t, .w32⟩ d x y (fun l => by rw [ex]; rfl) (fun l => by rw [ey]; rfl)
      (fun l => ?_), h.set (f := fun l => .int ((IT.bin op t a b).eval w s l.val)) (fun l => rfl) fun l => ?_⟩
    · simp only [okOp, Bool.or_eq_true, decide_eq_true_eq] at hop
      rcases hop with (rfl | rfl) | rfl <;> rfl
    · simp only [ex, ey, ival_int]; rfl
  · -- shift
    split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi
    subst hi
    rename_i t d x n _ _ a b hx hn
    have ex := opnd_sound h hx
    have en := opnd_sound h hn
    refine ⟨_, lockStep_shrT L _ sh ths ⟨t, .w32⟩ d x n (fun l => by rw [ex]; rfl) (fun l => by rw [en]; rfl),
      h.set (f := fun l => .int ((IT.shr t a b).eval w s l.val)) (fun l => rfl) fun l => ?_⟩
    simp only [ex, en, ival_int]; rfl
  · -- ldmatrix
    split at hi <;> [skip; cases hi]
    rename_i d0 d1 d2 d3 r off _ t ht
    simp only [Option.map_eq_some_iff] at hi
    obtain ⟨⟨b, k, i⟩, hf, rfl⟩ := hi
    have hr := List.find?_some hf
    simp only [rowOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hr
    replace hr := hr w hw s hs
    have hp : ∀ j < 32, row w s b k i j % 16 = 0 ∧ base b s ≤ row w s b k i j ∧
        row w s b k i j + 16 ≤ base b s + 8192 := row_facts w hw s hs _ (List.mem_of_find?_eq_some hf)
    have hT : TileAt sh (if b then Bt else A) (base b s) := by cases b <;> assumption
    refine ⟨_, lockStep_ldmatrixP L hL _ hb sh ths [d0, d1, d2, d3] rfl (.reg r off) (row w s b k i)
      (tileV (if b then Bt else A) (base b s) (row w s b k i)) (fun l => ?_) (fun j hj => (hp j hj).1)
      (fun j _ => by simp [CTAShared.mbarIn, HM]) (fun j hj (c : Nat) (hc : c < 8) => ?_),
      h.set4 (v := fun m => .frag b k i m) (fun m _ l => rfl) fun l => rfl⟩
    · have hv : (ths l).regs.get r = .int (t.eval w s l.val) := h _ _ ht l
      rw [addr_reg32, show (ths l).int? (.reg r) = some (t.eval w s l.val) by simp only [Thread.int?, eval_reg, hv]]
      exact congrArg some (hr l.val l.isLt)
    · obtain ⟨h16, h1, h2⟩ := hp j hj
      have hb2 : base b s % 2 = 0 := by unfold base; split <;> omega
      exact hT (row w s b k i j + 2 * c) (by omega) (by omega) (by omega)
  · -- mma
    split at hi <;> [skip; cases hi]
    dsimp only at hi
    split at hi <;> [skip; cases hi]
    rename_i d0 d1 d2 d3 a0 a1 a2 a3 b0 b1 c0 c1 c2 c3 _ _ k i _ i' m ha0 _ hc
    obtain ⟨hk, hi2, hi', hj, ha1, ha2, ha3, hb0, hb1, hc0, hc1, hc2, hc3⟩ := hc
    generalize m / 2 = j at *
    simp only [Option.some.injEq] at hi
    subst hi
    have hA (l : Fin 32) (m : Nat) (hm : m < 4) (e : Nat) (he : e < 2) {v : Val 𝕜}
        (hv : (SV.frag false k i m).Good A Bt C w s l.val v) :
        Tc.elemOfCell .bf16 (decide (e = 1)) v = some ((fragA A w i k l.val (2 * m + e) : 𝕜) : ExtReal 𝕜) := by
      obtain ⟨h1, h2⟩ := fragA_ok w hw s hs k hk i hi2 l.val l.isLt m hm e he
      rw [show v = _ from hv, half_eq _ _ _ _ _ _ _ he, h1, h2]; rfl
    have hB' (l : Fin 32) (m : Nat) (hm : m < 2) (e : Nat) (he : e < 2) {v : Val 𝕜}
        (hv : (SV.frag true k i' (2 * j + m)).Good A Bt C w s l.val v) :
        Tc.elemOfCell .bf16 (decide (e = 1)) v = some ((fragB Bt w (2 * i' + j) k l.val (2 * m + e) : 𝕜) : ExtReal 𝕜) := by
      obtain ⟨h1, h2⟩ := fragB_ok w hw s hs k hk i' hi' l.val l.isLt j hj m hm e he
      rw [show v = _ from hv, half_eq _ _ _ _ _ _ _ he, h1, h2]; rfl
    refine ⟨_, lockStep_mmaX L _ hb sh ths [d0, d1, d2, d3] [a0, a1, a2, a3] [b0, b1] [c0, c1, c2, c3] rfl
      (fragA A w i k) (fragB Bt w (2 * i' + j) k) (fun _ _ => 0) (fun l e he => ?_) (fun l e he => ?_)
      (fun l e he => ?_), h.set4 (v := fun e => .prod k i (2 * i' + j) e)
        (f := fun e l => .num .fp32 ((mmaAcc (fragA A w i k) (fragB Bt w (2 * i' + j) k) (fun _ _ => 0) l.val e : 𝕜) : ExtReal 𝕜))
        (fun e he l => ?_) fun l => rfl⟩
    · have g0 := h _ _ ha0 l; have g1 := h _ _ ha1 l; have g2 := h _ _ ha2 l; have g3 := h _ _ ha3 l
      interval_cases e
      exacts [hA l 0 (by decide) 0 (by decide) g0, hA l 0 (by decide) 1 (by decide) g0,
        hA l 1 (by decide) 0 (by decide) g1, hA l 1 (by decide) 1 (by decide) g1,
        hA l 2 (by decide) 0 (by decide) g2, hA l 2 (by decide) 1 (by decide) g2,
        hA l 3 (by decide) 0 (by decide) g3, hA l 3 (by decide) 1 (by decide) g3]
    · have g0 := h _ _ hb0 l; have g1 := h _ _ hb1 l
      interval_cases e
      exacts [hB' l 0 (by decide) 0 (by decide) g0, hB' l 0 (by decide) 1 (by decide) g0,
        hB' l 1 (by decide) 0 (by decide) g1, hB' l 1 (by decide) 1 (by decide) g1]
    · interval_cases e
      exacts [h _ _ hc0 l, h _ _ hc1 l, h _ _ hc2 l, h _ _ hc3 l]
    · exact congrArg (fun x : 𝕜 => (Val.num .fp32 (x : ExtReal 𝕜) : Val 𝕜)) (mmaAcc_frag A Bt w i _ k l.val e l.isLt he)
  · -- add
    split at hi <;> [skip; skip; cases hi]
    all_goals
      rename_i hx hy
      split at hi <;> [skip; cases hi]
      rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hi
      subst hi
      have ex := fun l => h _ _ hx l
      have ey := fun l => h _ _ hy l
      simp only [SV.Good] at ex ey
      refine ⟨_, lockStep_faddT L _ sh ths _ rfl _ _ _ (fun l => ?_) (fun l => ?_), h.set (fun l => ?_) fun l => rfl⟩
      · rw [eval_reg, ex]; rfl
      · rw [eval_reg, ey]; rfl
      · simp only [SV.Good, eval_reg, ex, ey, fval_num, List.foldl_append, List.foldl_cons, List.foldl_nil, add_comm]
  · cases hi

/-- A run of the table is a run of the block. -/
theorem run_sound {is : List Instr} : ∀ {E ths} {E' : Tab}, Holds A Bt C w s E ths → run E is = some E' →
    ∃ r, blockRun L (32 * w) sh is ths = .ok r ∧ Holds A Bt C w s E' r := by
  induction is with
  | nil => intro E ths E' h hr; cases hr; exact ⟨ths, rfl, h⟩
  | cons i is ih =>
    intro E ths E' h hr
    simp only [run, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨E1, h1, h2⟩ := hr
    obtain ⟨ths1, e1, H1⟩ := step_sound hL hw hs HA HB HM h h1
    obtain ⟨r, e2, H2⟩ := ih H1 h2
    exact ⟨r, by simp only [blockRun, List.foldlM_cons, e1]; exact e2, H2⟩

theorem runsTo_sound {is : List Instr} {F : Tab} (hr : runsTo E is F = true) (h : Holds A Bt C w s E ths) :
    ∃ r, blockRun L (32 * w) sh is ths = .ok r ∧
      ∀ l : Fin 32, F.Forall fun p => p.2.Good A Bt C w s l.val ((r l).regs.get (⟨p.1⟩ : Reg B32)) := by
  obtain ⟨E', h1, h2⟩ := Option.any_eq_true _ _ |>.mp hr
  obtain ⟨r, e, hE⟩ := run_sound hL hw hs HA HB HM h h1
  exact ⟨r, e, fun l => List.forall_iff_forall_mem.mpr fun p hp =>
    hE _ _ (of_decide_eq_true (List.all_eq_true.mp h2 p hp)) l⟩

end

end Sol.Tc.Gemm
