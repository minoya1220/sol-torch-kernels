import Sol.TcAnyM.CoverDefT

/-! # The cover tables, one store at a time (`CVq/` checks each) -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev)

/-- The cells store `q` writes. -/
def codesQ (T0 q : Nat) : List Nat := match stWrites T0 q with
  | some (_, ws) => (List.range 128).flatMap fun t => ws.map fun w => match pev (CT t) w.addr with
    | some p => 64 * (decRCT p).1 + (decRCT p).2
    | none => 9999
  | none => []

theorem codesOf_split (T0 : Nat) : codesOf T0 = codesQ T0 0 ++ (codesQ T0 1 ++ (codesQ T0 2 ++ (codesQ T0 3 ++ []))) := by
  have h : codesOf T0 = (List.range 4).flatMap (codesQ T0) := by unfold codesOf codesQ; rfl
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]

set_option maxRecDepth 100000 in
#lit cq9_0 : List Nat := codesQ 9 0
set_option maxRecDepth 100000 in
#lit cq9_1 : List Nat := codesQ 9 1
set_option maxRecDepth 100000 in
#lit cq9_2 : List Nat := codesQ 9 2
set_option maxRecDepth 100000 in
#lit cq9_3 : List Nat := codesQ 9 3
set_option maxRecDepth 100000 in
#lit cq10_0 : List Nat := codesQ 10 0
set_option maxRecDepth 100000 in
#lit cq10_1 : List Nat := codesQ 10 1
set_option maxRecDepth 100000 in
#lit cq10_2 : List Nat := codesQ 10 2
set_option maxRecDepth 100000 in
#lit cq10_3 : List Nat := codesQ 10 3
set_option maxRecDepth 100000 in
#lit cq11_0 : List Nat := codesQ 11 0
set_option maxRecDepth 100000 in
#lit cq11_1 : List Nat := codesQ 11 1
set_option maxRecDepth 100000 in
#lit cq11_2 : List Nat := codesQ 11 2
set_option maxRecDepth 100000 in
#lit cq11_3 : List Nat := codesQ 11 3

end Sol.TcAnyM.ThreadM
