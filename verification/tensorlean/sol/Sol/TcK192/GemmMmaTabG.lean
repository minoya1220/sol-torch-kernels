import Sol.TcK192.GemmLdTabG

/-! # The `mma.sync` places and operand terms

The trace's 96 `mma.sync` places (checked against the place kinds), a site's places in distinct
phases, and the shape of the recorded operand terms: each A and B operand is the low or high half
of a pack of two `ldmatrix` results or one such result itself, and each accumulator operand is 0 (checked by the kernel). -/

namespace Sol.TcK192.GemmAddrG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG Sol.TcK192.GemmInvG Sol.Tc.SymTc

def mmaPosL : List Nat := [887, 897, 907, 917, 927, 937, 947, 957, 991, 1001, 1011, 1021, 1031, 1041, 1051, 1061, 1095, 1105, 1115, 1125, 1135, 1145, 1155, 1165, 1243, 1253, 1263, 1273, 1283, 1293, 1303, 1313, 1407, 1417, 1427, 1437, 1447, 1457, 1467, 1477, 1511, 1521, 1531, 1541, 1551, 1561, 1571, 1581, 1615, 1625, 1635, 1645, 1655, 1665, 1675, 1685, 1763, 1773, 1783, 1793, 1803, 1813, 1823, 1833, 1927, 1937, 1947, 1957, 1967, 1977, 1987, 1997, 2031, 2041, 2051, 2061, 2071, 2081, 2091, 2101, 2135, 2145, 2155, 2165, 2175, 2185, 2195, 2205, 2283, 2293, 2303, 2313, 2323, 2333, 2343, 2353]

def mmaPosR (a b : Nat) : Bool := ((List.range b).drop a).all fun k => (kdAt k == .mma) == mmaPosL.contains k

set_option maxRecDepth 100000 in
theorem mmaPos_0 : mmaPosR 0 1100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_1 : mmaPosR 1100 2200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_2 : mmaPosR 2200 2698 = true := by decide +kernel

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

end Sol.TcK192.GemmAddrG
