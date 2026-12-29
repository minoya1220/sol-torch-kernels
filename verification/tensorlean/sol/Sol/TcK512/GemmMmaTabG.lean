import Sol.TcK512.GemmLdTabG

/-! # The `mma.sync` places and operand terms

The trace's 256 `mma.sync` places (checked against the place kinds), a site's places in distinct
phases, and the shape of the recorded operand terms: each A and B operand is the low or high half
of a pack of two `ldmatrix` results or one such result itself, and each accumulator operand is 0 (checked by the kernel). -/

namespace Sol.TcK512.GemmAddrG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG Sol.TcK512.GemmInvG Sol.Tc.SymTc

def mmaPosL : List Nat := [887, 897, 907, 917, 927, 937, 947, 957, 991, 1001, 1011, 1021, 1031, 1041, 1051, 1061, 1095, 1105, 1115, 1125, 1135, 1145, 1155, 1165, 1243, 1253, 1263, 1273, 1283, 1293, 1303, 1313, 1465, 1475, 1485, 1495, 1505, 1515, 1525, 1535, 1569, 1579, 1589, 1599, 1609, 1619, 1629, 1639, 1673, 1683, 1693, 1703, 1713, 1723, 1733, 1743, 1821, 1831, 1841, 1851, 1861, 1871, 1881, 1891, 2043, 2053, 2063, 2073, 2083, 2093, 2103, 2113, 2147, 2157, 2167, 2177, 2187, 2197, 2207, 2217, 2251, 2261, 2271, 2281, 2291, 2301, 2311, 2321, 2399, 2409, 2419, 2429, 2439, 2449, 2459, 2469, 2621, 2631, 2641, 2651, 2661, 2671, 2681, 2691, 2725, 2735, 2745, 2755, 2765, 2775, 2785, 2795, 2829, 2839, 2849, 2859, 2869, 2879, 2889, 2899, 2977, 2987, 2997, 3007, 3017, 3027, 3037, 3047, 3199, 3209, 3219, 3229, 3239, 3249, 3259, 3269, 3303, 3313, 3323, 3333, 3343, 3353, 3363, 3373, 3407, 3417, 3427, 3437, 3447, 3457, 3467, 3477, 3555, 3565, 3575, 3585, 3595, 3605, 3615, 3625, 3777, 3787, 3797, 3807, 3817, 3827, 3837, 3847, 3881, 3891, 3901, 3911, 3921, 3931, 3941, 3951, 3985, 3995, 4005, 4015, 4025, 4035, 4045, 4055, 4133, 4143, 4153, 4163, 4173, 4183, 4193, 4203, 4297, 4307, 4317, 4327, 4337, 4347, 4357, 4367, 4401, 4411, 4421, 4431, 4441, 4451, 4461, 4471, 4505, 4515, 4525, 4535, 4545, 4555, 4565, 4575, 4653, 4663, 4673, 4683, 4693, 4703, 4713, 4723, 4817, 4827, 4837, 4847, 4857, 4867, 4877, 4887, 4921, 4931, 4941, 4951, 4961, 4971, 4981, 4991, 5025, 5035, 5045, 5055, 5065, 5075, 5085, 5095, 5173, 5183, 5193, 5203, 5213, 5223, 5233, 5243]

def mmaPosR (a b : Nat) : Bool := ((List.range b).drop a).all fun k => (kdAt k == .mma) == mmaPosL.contains k

set_option maxRecDepth 100000 in
theorem mmaPos_0 : mmaPosR 0 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_1 : mmaPosR 1000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_2 : mmaPosR 2000 3000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_3 : mmaPosR 3000 4000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_4 : mmaPosR 4000 5000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mmaPos_5 : mmaPosR 5000 5588 = true := by decide +kernel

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

end Sol.TcK512.GemmAddrG
