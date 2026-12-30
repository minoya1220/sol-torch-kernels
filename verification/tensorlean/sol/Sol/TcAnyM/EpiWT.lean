import Sol.TcAnyM.GridW2T
import Sol.TcAnyM.OutCellT

/-! # The output writes' cells and values, for `T` tiles

Each output write of the drain for `T0` tiles, in each lane `t`, has address `outPT r cc` for a tile
row `r < 64` and even column `cc`, and value the pack of two epilogue load elements whose stored
chains are row `r` of A against rows `cc` and `cc + 1` of B (`outOK`; checked along the drains, in
eight parts of 16 lanes, by `walkV`, in `WV/`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal

/-- The C cell polynomial of tile row `r`, column `cc`:
`pC + 2 (64 n (64 m cz + 64 cx + r) + 64 cy + cc)`, `m = mP`, `n = nP` tiles. -/
def outPT (r cc : Nat) : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (add (scale 128 (atom 1)) (add (scale (128 * r) nP) (const (2 * cc))))))

def baseCPT : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (scale 128 (atom 1))))

/-- The tile row and column a write polynomial names, read at all symbols 0 (`nP = 1`). -/
def decRCT (p : Sol.Tc.Poly.Poly) : Nat × Nat :=
  let v := (eval (fun _ => 0) (sub p baseCPT)).toNat
  (v / 128, v % 128 / 2)

/-- An output half: the bf16 conversion of an epilogue load element. -/
def ldVarT : SymTerm → Option (Nat × Nat)
  | .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m)) =>
    if md.sat then none else some (s, m)
  | _ => none

/-- An output write's value: two halves. -/
def valVarsT : SymTerm → Option ((Nat × Nat) × (Nat × Nat))
  | .app2 (.pack .b32) a b => match ldVarT a, ldVarT b with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

/-- The stored chain a load element `(s, m)` of thread `t` reads: its writer, the chain's
parameters. -/
def srcCP (T0 t s m : Nat) : Option (Nat × CP) :=
  let e := wrTT.getD (32 * t + 4 * (s - 749) + (m - 2)) 0
  let h := (ldAT t s + 4 * (m - 2)) % 8 / 4
  match (stwOf T0).lookup (711 + e % 16) with
  | some (_, V0) => match readV V0 with
    | some (_, p1, p2) => some (e / 16 % 128, if h = 0 then p1 else p2)
    | none => none
  | none => none

/-- That chain is row `r` of A against row `cc` of B. -/
def cellT (T0 t s m r cc : Nat) : Bool :=
  match srcCP T0 t s m with
  | some (o, p) => cpCellOK p && RAs (p.g.headD 0) (o / 32) + (MmaShape.cAt (o % 32) p.j).1 == r &&
      RBs (p.g.headD 0) (o / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o % 32) p.j).2 == cc
  | none => false

/-- An output write's check in lane `t`. -/
def outOK (T0 t : Nat) (w : SymGlobalWrite) : Bool :=
  match valVarsT w.val with
  | some ((s1, m1), (s2, m2)) =>
    decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6) &&
    match pev (CT t) w.addr with
    | some p =>
      let rc := decRCT p
      sub p (outPT rc.1 rc.2) == [] && decide (rc.1 < 64) && rc.2 % 2 == 0 &&
        cellT T0 t s1 m1 rc.1 rc.2 && cellT T0 t s2 m2 rc.1 (rc.2 + 1)
    | none => false
  | none => false

def stvVOK (T0 a : Nat) (c : CSt) : Bool :=
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => match gi.instr with
      | .stv .global .. => match iexL (stwOf T0) c.regs gi with
        | some r => r.writes.all fun w => (List.range' (16 * a) 16).all fun t => outOK T0 t w
        | none => false
      | _ => true
    | _ => true
  | [] => true

def walkV (T0 a : Nat) : Nat → CSt → Bool
  | 0, _ => true
  | n + 1, c => stvVOK T0 a c && match ctstep Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) c with
    | some (c', _) => walkV T0 a n c'
    | none => true

theorem walkV_sound {T0 a : Nat} :
    ∀ {n : Nat} {c : CSt}, walkV T0 a n c = true → ∀ j < n, ∀ c',
      cstepN Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) j c = some c' → stvVOK T0 a c' = true
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, c, h, j, hj, c', hc => by
    simp only [walkV, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
    | succ j =>
      simp only [cstepN] at hc
      split at h1
      · rename_i c2 r hst
        rw [hst] at hc
        exact walkV_sound h1 j (by omega) c' hc
      · rename_i hst
        rw [hst] at hc; cases hc

end Sol.TcAnyM.ThreadM
