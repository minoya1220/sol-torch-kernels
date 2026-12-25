import Sol.Tc.GemmLdTabG

/-! # The `mma.sync` places and operand terms

The trace's 128 `mma.sync` places (checked against the place kinds), a site's places in distinct
phases, and the shape of the recorded operand terms: each A and B operand is the low or high half
of a pack of two `ldmatrix` results or one such result itself, and each accumulator operand is 0 (checked by the kernel). -/

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc

def mmaPosL : List Nat := [887, 897, 907, 917, 927, 937, 947, 957, 991, 1001, 1011, 1021, 1031, 1041, 1051, 1061, 1095, 1105, 1115, 1125, 1135, 1145, 1155, 1165, 1243, 1253, 1263, 1273, 1283, 1293, 1303, 1313, 1465, 1475, 1485, 1495, 1505, 1515, 1525, 1535, 1569, 1579, 1589, 1599, 1609, 1619, 1629, 1639, 1673, 1683, 1693, 1703, 1713, 1723, 1733, 1743, 1821, 1831, 1841, 1851, 1861, 1871, 1881, 1891, 1985, 1995, 2005, 2015, 2025, 2035, 2045, 2055, 2089, 2099, 2109, 2119, 2129, 2139, 2149, 2159, 2193, 2203, 2213, 2223, 2233, 2243, 2253, 2263, 2341, 2351, 2361, 2371, 2381, 2391, 2401, 2411, 2505, 2515, 2525, 2535, 2545, 2555, 2565, 2575, 2609, 2619, 2629, 2639, 2649, 2659, 2669, 2679, 2713, 2723, 2733, 2743, 2753, 2763, 2773, 2783, 2861, 2871, 2881, 2891, 2901, 2911, 2921, 2931]

def mmaPosR (a b : Nat) : Bool := ((List.range b).drop a).all fun k => (kdAt k == .mma) == mmaPosL.contains k

set_option maxRecDepth 100000 in
theorem mmaPos_0 : mmaPosR 0 1100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_1 : mmaPosR 1100 2200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_2 : mmaPosR 2200 3276 = true := by decide +kernel

/-- A site's `mma.sync` places lie in distinct phases. -/
def mmaSitePhOK : Bool := (mmaPosL.map fun k => ((keyAt k).1, ph k)).Nodup

set_option maxRecDepth 100000 in
theorem mmaSitePhOK_ok : mmaSitePhOK = true := by decide +kernel

/-- An `ldmatrix` result item. -/
def isRow : Var → Bool
  | .warpValue _ p 0 => p % 16 == 4
  | _ => false

/-- A variable (as its own low half), or the low (`false`) or high half of a pack of two
variables: the two and the half. -/
def selVar : SymTerm → Option (Var × Var × Bool)
  | .var x => some (x, x, false)
  | .app1 (.lo .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, false)
  | .app1 (.hi .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, true)
  | _ => none

/-- An operand term of that form over two row items. -/
def rowOp (t : SymTerm) : Bool := match selVar t with
  | some (x, y, _) => isRow x && isRow y
  | none => false

/-- The constant 0. -/
def isZero : SymTerm → Bool
  | .const z => decide (z = 0)
  | _ => false

/-- Four A operands, two B operands, four accumulators of 0. -/
def mmaShapeOK : Bool := mmaL.all fun (_, As, Bs, Cs) =>
  As.length == 4 && Bs.length == 2 && Cs.length == 4 && As.all rowOp && Bs.all rowOp &&
    Cs.all isZero

set_option maxRecDepth 100000 in
theorem mmaShapeOK_ok : mmaShapeOK = true := by decide +kernel

end Sol.Tc.GemmAddrG
