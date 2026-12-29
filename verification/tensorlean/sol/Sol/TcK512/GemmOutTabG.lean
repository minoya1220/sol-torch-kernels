import Sol.TcK512.GemmFragG
import Reconstruct.Bridge

/-! # The GEMM's function: the epilogue's sums, and the output tables

An add tree's value is its leaves' exact sum (`tree_eval`). The 16 output writes (`wrLitG`) and the
check that each output column is a tree of 16 products of row `r` of A against row `c` of B, one
per k-chunk (`outPart`, run in `GemmOutP0` to `GemmOutP7`). -/

namespace Sol.TcK512.GemmOutG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmAddrG Sol.TcK512.GemmEnvG Sol.TcK512.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert

/-- A tree of exact f32 additions over 0 and `mma` products. -/
def addTree : SymTerm → Bool
  | .const 0 => true
  | .var (.warpValue _ p 0) => p % 16 == 6
  | .app2 (.fbin .add m .f32) a b => !m.sat && addTree a && addTree b
  | _ => false

/-- Its product leaves, in order. -/
def leaves : SymTerm → List Var
  | .var v => [v]
  | .app2 _ a b => leaves a ++ leaves b
  | _ => []

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem scalar_zero : FP.scalar (𝕜 := 𝕜) .f32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  simp [FP.scalar, FTy.packed, FTy.fmt, ofVal_zero]

/-- Such a tree's value: the sum of its leaves', exactly. -/
theorem tree_eval {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {f : Var → 𝕜} :
    ∀ (t : SymTerm), addTree t = true → (∀ v ∈ leaves t, env v = some (.num .fp32 (f v : ExtReal 𝕜))) →
      ∃ u, t.evalVal env M = some u ∧ FP.scalar .f32 u = some (((leaves t).map f).sum : ExtReal 𝕜)
  | .const z, h, _ => by
    have hz : z = 0 := by
      unfold addTree at h; split at h <;> first | (rename_i he; cases he; rfl) | simp_all
    subst hz
    exact ⟨_, rfl, by simpa [leaves] using scalar_zero⟩
  | .var v, h, hl => by
    refine ⟨_, hl v (by simp [leaves]), ?_⟩
    simp [leaves, FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]
  | .app2 f2 a b, h, hl => by
    have hx : ∃ m : FMods, f2 = .fbin .add m .f32 ∧ m.sat = false ∧ addTree a = true ∧ addTree b = true := by
      unfold addTree at h
      split at h
      all_goals first
        | (rename_i m a' b' he
           obtain ⟨h1, h2, h3⟩ := he
           simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
           exact ⟨m, h1, h.1.1, h2 ▸ h.1.2, h3 ▸ h.2⟩)
        | simp_all
    obtain ⟨m, rfl, hm, ha, hb⟩ := hx
    obtain ⟨u, hu, hsu⟩ := tree_eval a ha (fun v hv => hl v (by simp [leaves, hv]))
    obtain ⟨w, hw, hsw⟩ := tree_eval b hb (fun v hv => hl v (by simp [leaves, hv]))
    refine ⟨.num .fp32 ((((leaves a).map f).sum + ((leaves b).map f).sum : 𝕜) : ExtReal 𝕜), ?_, ?_⟩
    · simp only [SymTerm.evalVal, Option.bind_eq_bind]
      rw [hu, Option.bind_some, hw, Option.bind_some]
      rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M .add m hm .f32 rfl, hsu, hsw]
      rfl
    · simp [leaves, FP.scalar, FTy.packed, FTy.fmt, FP.ofVal, List.sum_append]
  | .unknown, h, _ => by simp [addTree] at h
  | .app1 _ _, h, _ => by simp [addTree] at h
  | .app3 _ _ _ _, h, _ => by simp [addTree] at h

/-! ## The output's tables -/

open Sol.TcK512.GemmFragG Sol.TcK512.GemmGridG Sol.TcK512.GemmEpiTabG
open Sol.Tc.Poly (pev eval sub add scale mul atom const)

/-- The `mma` sites, in order. -/
def mmaSites : List Nat := (mmaL.take 32).map (·.1.1)

/-- An `mma` key's table index. -/
def kIdx (s n : Nat) : Nat := 32 * n + mmaSites.idxOf s

-- The blocks' rows by key index and warp: `RAf`, `RBf`, `boF`.
set_option maxRecDepth 100000 in
#lit rowTG : List (List (Nat × Nat × Nat)) := (List.range 256).map fun ki =>
  (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w, RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
    boF (mmaSites.getD (ki % 32) 0) (ki / 32))

def rowTOK : Bool := rowTG == (List.range 256).map fun ki =>
  (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w, RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
    boF (mmaSites.getD (ki % 32) 0) (ki / 32))

set_option maxRecDepth 100000 in
theorem rowTOK_ok : rowTOK = true := by decide +kernel

/-- An output half: the bf16 conversion of an epilogue load element. -/
def ldVar : SymTerm → Option (Nat × Nat)
  | .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m)) =>
    if md.sat then none else some (s, m)
  | _ => none

/-- An output write's value: two halves. -/
def valVars : SymTerm → Option ((Nat × Nat) × (Nat × Nat))
  | .app2 (.pack .b32) a b => match ldVar a, ldVar b with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

-- The load elements' writers, by thread and element.
set_option maxRecDepth 100000 in
#lit wrT2G : List (List Nat) := (List.range 128).map fun t => (List.range 32).map fun x => wrT.getD (32 * t + x) 0

def wrT2OK : Bool := wrT2G.flatten == wrT && wrT2G.length == 128 && wrT2G.all (·.length == 32)

set_option maxRecDepth 100000 in
theorem wrT2OK_ok : wrT2OK = true := by decide +kernel

theorem getD_flatten {α : Type} {n : Nat} {d : α} : ∀ (L : List (List α)), (∀ row ∈ L, row.length = n) →
    ∀ t x, t < L.length → x < n → (L.getD t []).getD x d = L.flatten.getD (n * t + x) d
  | [], _, t, _, ht, _ => by simp at ht
  | row :: L, h, t, x, ht, hx => by
    have hr := h row (by simp)
    cases t with
    | zero =>
      simp only [List.getD_cons_zero, List.flatten_cons, Nat.mul_zero, Nat.zero_add]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : x < row.length)]
    | succ t =>
      simp only [List.getD_cons_succ, List.flatten_cons]
      rw [getD_flatten L (fun r hr' => h r (by simp [hr'])) t x (by simp at ht; omega) hx]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hr, Nat.mul_succ]; omega),
        show n * (t + 1) + x - row.length = n * t + x by rw [hr, Nat.mul_succ]; omega]

theorem wrT2_get {t x : Nat} (ht : t < 128) (hx : x < 32) : (wrT2G.getD t []).getD x 0 = wrT.getD (32 * t + x) 0 := by
  have hok := wrT2OK_ok
  simp only [wrT2OK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨hf, hl⟩, hrows⟩ := hok
  rw [getD_flatten wrT2G (fun r hr => by simpa using hrows r hr) t x (by omega) hx, hf]

/-- The stored sum a load element of thread `t` reads: the writer thread, and the tree. -/
def srcTree (t s m : Nat) : Option (Nat × SymTerm) :=
  let e := (wrT2G.getD t []).getD (4 * (s - 749) + (m - 2)) 0
  let h := (ldA t s + 4 * (m - 2)) % 8 / 4
  match stwL.lookup (711 + e % 16) with
  | some (_, .app2 (.pack .b64) T0 T1) => some (e / 16 % 128, if h = 0 then T0 else T1)
  | _ => none

/-- A product leaf of writer `o`'s tree: its A row, B row and k-chunk. -/
def leafRC (o : Nat) : Var → Option (Nat × Nat × Nat)
  | .warpValue s p 0 =>
    if p % 16 = 6 ∧ p / 16 % 16 < 4 ∧ (mmaL.lookup (s, p / 256)).isSome ∧ mmaSites.idxOf s < 32 ∧ p / 256 < 8 then
      let (ra, rb, bo) := (rowTG.getD (kIdx s (p / 256)) []).getD (o / 32) (0, 0, 0)
      let j := p / 16 % 16
      some (ra + (o % 32 / 4 + 8 * (j / 2)), rb + (2 * (o % 32 % 4) + j % 2) + 8 * bo, chunk s (p / 256))
    else none
  | _ => none

/-- One output column of row `r`: a tree whose 16 leaves are row `r` of A against row `cc` of B, one
leaf per k-chunk. -/
def cellOK (t s m r cc : Nat) : Bool :=
  match srcTree t s m with
  | some (o, T) => addTree T && (leaves T).length == 32 &&
    (leaves T).all (fun v => match leafRC o v with
      | some (ra, rb, _) => ra == r && rb == cc
      | none => false) &&
    (List.range 32).all fun ch => ((leaves T).map fun v => ((leafRC o v).map (·.2.2)).getD 99).count ch == 1
  | none => false

-- The 16 output writes.
set_option maxRecDepth 100000 in
#lit wrLitG : List (SymTerm × SymTerm) :=
  match wrList 26, wrList 49, wrList 72, wrList 92 with
  | some l1, some l2, some l3, some l4 => (l1 ++ l2 ++ l3 ++ l4).map fun w => (w.addr, w.val)
  | _, _, _, _ => []

def wrLitOK : Bool :=
  match wrList 26, wrList 49, wrList 72, wrList 92 with
  | some l1, some l2, some l3, some l4 => wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wrLitOK_ok : wrLitOK = true := by decide +kernel

/-- The C cell polynomial of tile row `r`, column `cc`:
`pC + 2 (64 n (64 m cz + 64 cx + r) + 64 cy + cc)`, with `m = mP`, `n = nP` tiles. -/
def outP (r cc : Nat) : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (add (scale 128 (atom 1)) (add (scale (128 * r) nP) (const (2 * cc))))))

/-- The tile's part of `outP`. -/
def baseCP : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (scale 128 (atom 1))))

/-- The tile row and column a write polynomial names, read at all symbols 0 (so `nP = 1`). -/
def decRC (p : Sol.Tc.Poly.Poly) : Nat × Nat :=
  let v := (eval (fun _ => 0) (sub p baseCP)).toNat
  (v / 128, v % 128 / 2)

/-- The output check for threads `[16 a, 16 a + 16)`: each write's address is `outP r cc` for an even
`cc`, and its two halves are columns `cc`, `cc + 1` of row `r`. -/
def outPart (a : Nat) : Bool := wrLitG.all fun (ad, v) => match valVars v with
  | some ((s1, m1), (s2, m2)) => (List.range' (16 * a) 16).all fun t => match pev (CT t) ad with
    | some p =>
      let rc := decRC p
      Sol.Tc.Poly.sub p (outP rc.1 rc.2) == [] && decide (rc.1 < 64) && rc.2 % 2 == 0 &&
        cellOK t s1 m1 rc.1 rc.2 && cellOK t s2 m2 rc.1 (rc.2 + 1) &&
        decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6)
    | none => false
  | none => false

end Sol.TcK512.GemmOutG
