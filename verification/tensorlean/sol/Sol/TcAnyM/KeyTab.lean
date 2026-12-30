import Sol.TcAnyM.EventLitG
import Sol.TcAnyM.PlacesT

/-! # The T-tile run's instruction keys as formulas in T

At each place where the next instruction is not plain: its kind, site and occurrence. Three tables, as
for the events: the prologue's (occurrence 0), one trip's (occurrence its base plus the trip's index),
and the tail's (occurrence `T - d` at a loop site, else 0). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The prologue's keyed places: kind and site (occurrence 0). -/
def preK : List (Nat × Kd × Nat) :=
  [(230, .stvsh, 114), (234, .stvsh, 116), (238, .stvsh, 118), (242, .stvsh, 120), (246, .stvsh, 122),
   (250, .stvsh, 124), (254, .stvsh, 126), (258, .stvsh, 128), (260, .stvsh, 129), (262, .stvsh, 130),
   (264, .stvsh, 131), (266, .stvsh, 132), (274, .stvsh, 136), (278, .stvsh, 138), (282, .stvsh, 140),
   (286, .stvsh, 142), (290, .stvsh, 144), (294, .stvsh, 146), (298, .stvsh, 148), (302, .stvsh, 150),
   (304, .stvsh, 151), (306, .stvsh, 152), (308, .stvsh, 153), (310, .stvsh, 154), (312, .bar, 155),
   (351, .cpa, 175), (355, .cpa, 177), (359, .cpa, 179), (363, .cpa, 181), (367, .cpa, 183),
   (371, .cpa, 185), (375, .cpa, 187), (378, .cpa, 189), (381, .commit, 190), (481, .cpa, 240),
   (485, .cpa, 242), (489, .cpa, 244), (493, .cpa, 246), (497, .cpa, 248), (501, .cpa, 250),
   (505, .cpa, 252), (509, .cpa, 254), (511, .commit, 255), (549, (.wait 1), 274), (551, .bar, 275),
   (559, .ldm, 279), (561, .ldm, 280), (569, .ldm, 284), (571, .ldm, 285), (802, .ldm, 399),
   (804, .ldm, 400), (814, .ldm, 405), (815, .ldm, 406)]

/-- One trip's keyed places: kind, site and the occurrence at trip 0. -/
def tripK : List (Nat × Kd × Nat × Nat) :=
  [(0, .cpa, 422, 0), (4, .cpa, 424, 0), (8, .cpa, 426, 0), (12, .cpa, 428, 0), (18, .cpa, 431, 0),
   (22, .cpa, 433, 0), (26, .cpa, 435, 0), (29, .cpa, 437, 0), (31, .commit, 438, 0), (41, .mma, 443, 0),
   (51, .mma, 448, 0), (61, .mma, 453, 0), (71, .mma, 458, 0), (81, .mma, 463, 0), (91, .mma, 468, 0),
   (101, .mma, 473, 0), (111, .mma, 478, 0), (129, .ldm, 487, 0), (131, .ldm, 488, 0), (141, .ldm, 493, 0),
   (143, .ldm, 494, 0), (145, .mma, 495, 0), (155, .mma, 500, 0), (165, .mma, 505, 0), (175, .mma, 510, 0),
   (185, .mma, 515, 0), (195, .mma, 520, 0), (205, .mma, 525, 0), (215, .mma, 530, 0), (233, .ldm, 539, 0),
   (235, .ldm, 540, 0), (245, .ldm, 545, 0), (247, .ldm, 546, 0), (249, .mma, 547, 0), (259, .mma, 552, 0),
   (269, .mma, 557, 0), (279, .mma, 562, 0), (289, .mma, 567, 0), (299, .mma, 572, 0), (309, .mma, 577, 0),
   (319, .mma, 582, 0), (373, (.wait 1), 609, 0), (375, .bar, 610, 0), (383, .ldm, 614, 0),
   (385, .ldm, 615, 0), (393, .ldm, 619, 0), (395, .ldm, 620, 0), (397, .mma, 621, 0), (407, .mma, 626, 0),
   (417, .mma, 631, 0), (427, .mma, 636, 0), (437, .mma, 641, 0), (447, .mma, 646, 0), (457, .mma, 651, 0),
   (467, .mma, 656, 0), (534, .ldm, 399, 1), (536, .ldm, 400, 1), (546, .ldm, 405, 1), (547, .ldm, 406, 1)]

/-- The tail's keyed places: kind, site and, at a loop site, `d` with occurrence `T - d`. -/
def tailK : List (Nat × Kd × Nat × Option Nat) :=
  [(8, .ldm, 614, some 3), (10, .ldm, 615, some 3), (18, .ldm, 619, some 3), (20, .ldm, 620, some 3),
   (22, .mma, 621, some 3), (32, .mma, 626, some 3), (42, .mma, 631, some 3), (52, .mma, 636, some 3),
   (62, .mma, 641, some 3), (72, .mma, 646, some 3), (82, .mma, 651, some 3), (92, .mma, 656, some 3),
   (159, .ldm, 399, some 2), (161, .ldm, 400, some 2), (171, .ldm, 405, some 2), (172, .ldm, 406, some 2),
   (176, .commit, 438, some 2), (186, .mma, 443, some 2), (196, .mma, 448, some 2), (206, .mma, 453, some 2),
   (216, .mma, 458, some 2), (226, .mma, 463, some 2), (236, .mma, 468, some 2), (246, .mma, 473, some 2),
   (256, .mma, 478, some 2), (274, .ldm, 487, some 2), (276, .ldm, 488, some 2), (286, .ldm, 493, some 2),
   (288, .ldm, 494, some 2), (290, .mma, 495, some 2), (300, .mma, 500, some 2), (310, .mma, 505, some 2),
   (320, .mma, 510, some 2), (330, .mma, 515, some 2), (340, .mma, 520, some 2), (350, .mma, 525, some 2),
   (360, .mma, 530, some 2), (378, .ldm, 539, some 2), (380, .ldm, 540, some 2), (390, .ldm, 545, some 2),
   (392, .ldm, 546, some 2), (394, .mma, 547, some 2), (404, .mma, 552, some 2), (414, .mma, 557, some 2),
   (424, .mma, 562, some 2), (434, .mma, 567, some 2), (444, .mma, 572, some 2), (454, .mma, 577, some 2),
   (464, .mma, 582, some 2), (518, (.wait 1), 609, some 2), (520, .bar, 610, some 2),
   (528, .ldm, 614, some 2), (530, .ldm, 615, some 2), (538, .ldm, 619, some 2), (540, .ldm, 620, some 2),
   (542, .mma, 621, some 2), (552, .mma, 626, some 2), (562, .mma, 631, some 2), (572, .mma, 636, some 2),
   (582, .mma, 641, some 2), (592, .mma, 646, some 2), (602, .mma, 651, some 2), (612, .mma, 656, some 2),
   (679, .ldm, 399, some 1), (681, .ldm, 400, some 1), (691, .ldm, 405, some 1), (692, .ldm, 406, some 1),
   (696, .commit, 438, some 1), (706, .mma, 443, some 1), (716, .mma, 448, some 1), (726, .mma, 453, some 1),
   (736, .mma, 458, some 1), (746, .mma, 463, some 1), (756, .mma, 468, some 1), (766, .mma, 473, some 1),
   (776, .mma, 478, some 1), (794, .ldm, 487, some 1), (796, .ldm, 488, some 1), (806, .ldm, 493, some 1),
   (808, .ldm, 494, some 1), (810, .mma, 495, some 1), (820, .mma, 500, some 1), (830, .mma, 505, some 1),
   (840, .mma, 510, some 1), (850, .mma, 515, some 1), (860, .mma, 520, some 1), (870, .mma, 525, some 1),
   (880, .mma, 530, some 1), (898, .ldm, 539, some 1), (900, .ldm, 540, some 1), (910, .ldm, 545, some 1),
   (912, .ldm, 546, some 1), (914, .mma, 547, some 1), (924, .mma, 552, some 1), (934, .mma, 557, some 1),
   (944, .mma, 562, some 1), (954, .mma, 567, some 1), (964, .mma, 572, some 1), (974, .mma, 577, some 1),
   (984, .mma, 582, some 1), (1038, (.wait 1), 609, some 1), (1040, .bar, 610, some 1),
   (1048, .ldm, 614, some 1), (1050, .ldm, 615, some 1), (1058, .ldm, 619, some 1),
   (1060, .ldm, 620, some 1), (1062, .mma, 621, some 1), (1072, .mma, 626, some 1),
   (1082, .mma, 631, some 1), (1092, .mma, 636, some 1), (1102, .mma, 641, some 1),
   (1112, .mma, 646, some 1), (1122, .mma, 651, some 1), (1132, .mma, 656, some 1),
   (1211, (.wait 0), 696, none), (1213, .bar, 697, none), (1241, .stsh, 711, none), (1243, .stsh, 712, none),
   (1245, .stsh, 713, none), (1247, .stsh, 714, none), (1249, .stsh, 715, none), (1251, .stsh, 716, none),
   (1253, .stsh, 717, none), (1255, .stsh, 718, none), (1257, .stsh, 719, none), (1259, .stsh, 720, none),
   (1261, .stsh, 721, none), (1263, .stsh, 722, none), (1265, .stsh, 723, none), (1267, .stsh, 724, none),
   (1269, .stsh, 725, none), (1271, .stsh, 726, none), (1273, .bar, 727, none), (1317, .ldvsh, 749, none),
   (1319, .ldvsh, 750, none), (1321, .ldvsh, 751, none), (1323, .ldvsh, 752, none),
   (1325, .ldvsh, 753, none), (1327, .ldvsh, 754, none), (1329, .ldvsh, 755, none),
   (1331, .ldvsh, 756, none), (1409, .stvg, 796, none), (1432, .stvg, 808, none), (1455, .stvg, 820, none),
   (1475, .stvg, 831, none)]

/-- A tail key's occurrence: `T - d` at a loop site, else 0. -/
def tOcc (T : Nat) : Option Nat → Nat
  | some d => T - d
  | none => 0

/-- The key at step `k` of the T-tile run. -/
def keyF (T k : Nat) : Option (Kd × Nat × Option Nat) :=
  if k < 846 then (preK.lookup k).map fun x => (x.1, x.2, some 0)
  else if k ≤ barLast T then
    (tripK.lookup ((k - 846) % 578)).map fun x => (x.1, x.2.1, some (x.2.2 + (k - 846) / 578))
  else (tailK.lookup (k - barLast T)).map fun x => (x.1, x.2.1, some (tOcc T x.2.2))

end Sol.TcAnyM
