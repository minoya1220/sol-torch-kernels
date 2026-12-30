import Sol.TcAnyM.EpiWT

/-! # The cells the drain's output stores write (tables and coverage) -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal
open Sol.Tc.Gemm (body flat)

/-! ## The stores' places in the drain -/

/-- The drain index of store `q` (of 4). -/
def stvJ (T0 q : Nat) : Nat := barLast T0 + ([1409, 1432, 1455, 1475].getD q 0) - 4134

/-- The drain's state at store `q`, from the last checkpoint. -/
def stState (T0 q : Nat) : Option CSt :=
  if T0 = 9 then cstepN body (iexL (stwOf T0)) (decS T0) (stvJ T0 q - 1900) (ckD9.getD 19 s4134)
  else if T0 = 10 then cstepN body (iexL (stwOf T0)) (decS T0) (stvJ T0 q - 2500) (ckD10.getD 25 s4134)
  else cstepN body (iexL (stwOf T0)) (decS T0) (stvJ T0 q - 3100) (ckD11.getD 31 s4134)

theorem stState_eq {T0 q : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hq : q < 4) :
    stState T0 q = recD T0 (stvJ T0 q) := by
  have hd : 1409 ≤ [1409, 1432, 1455, 1475].getD q 0 := by interval_cases q <;> decide
  rcases hT0 with rfl | rfl | rfl
  · simp only [stState, if_true]
    unfold recD
    rw [show stvJ 9 q = 1900 + (stvJ 9 q - 1900) by unfold stvJ barLast; omega, cstepN_add]
    have hk := ck9_at; unfold recD at hk; rw [hk, Option.bind_some, Nat.add_sub_cancel_left]
  · simp only [stState, show (10 : Nat) ≠ 9 by omega, if_false, if_true]
    unfold recD
    rw [show stvJ 10 q = 2500 + (stvJ 10 q - 2500) by unfold stvJ barLast; omega, cstepN_add]
    have hk := ck10_at; unfold recD at hk; rw [hk, Option.bind_some, Nat.add_sub_cancel_left]
  · simp only [stState, show (11 : Nat) ≠ 9 by omega, show (11 : Nat) ≠ 10 by omega, if_false]
    unfold recD
    rw [show stvJ 11 q = 3100 + (stvJ 11 q - 3100) by unfold stvJ barLast; omega, cstepN_add]
    have hk := ck11_at; unfold recD at hk; rw [hk, Option.bind_some, Nat.add_sub_cancel_left]

/-- Store `q`'s instruction and recorded writes. -/
def stWrites (T0 q : Nat) : Option (GInstr × List SymGlobalWrite) :=
  match stState T0 q with
  | some c => match c.fr with
    | f :: _ => match f.dec body with
      | some (.instr gi) => match gi.instr with
        | .stv .global .. => (iexL (stwOf T0) c.regs gi).map fun r => (gi, r.writes)
        | _ => none
      | _ => none
    | [] => none
  | none => none

/-- The cells the stores write: `64 r + cc` for each store, lane and write. -/
def codesOf (T0 : Nat) : List Nat := (List.range 4).flatMap fun q => match stWrites T0 q with
  | some (_, ws) => (List.range 128).flatMap fun t => ws.map fun w => match pev (CT t) w.addr with
    | some p => 64 * (decRCT p).1 + (decRCT p).2
    | none => 9999
  | none => []

set_option maxRecDepth 100000 in
#lit codes9 : List Nat := codesOf 9
set_option maxRecDepth 100000 in
#lit codes10 : List Nat := codesOf 10
set_option maxRecDepth 100000 in
#lit codes11 : List Nat := codesOf 11

/-- The cell list covers every even column of every row. -/
def coverOK (l : List Nat) : Bool := (List.range 64).all fun r => (List.range 32).all fun c2 => l.contains (64 * r + 2 * c2)


end Sol.TcAnyM.ThreadM
