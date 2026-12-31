import Sol.TcAnyM.CountT

/-! # At T = 8 (K = 512) the formulas give the K = 512 proof's lists

The lists below are copied from `Sol/TcK512/GemmInvG.lean` (`barsL`, `cmsL`, `waitsL`, `cpaPos`,
`endPos`); the two files cannot be imported together because of a name clash. -/

namespace Sol.TcAnyM

def placesOf (T : Nat) (p : Kd → Bool) : List Nat := (List.range (endT T)).filter fun k => (kdF T k).any p

def waitsOf (T : Nat) : List (Nat × Nat) := (List.range (endT T)).filterMap fun k =>
  match kdF T k with
  | some (.wait n) => some (k, n)
  | _ => none

theorem k512_bars : placesOf 8 (· == .bar) = [312, 551, 1221, 1799, 2377, 2955, 3533, 4111, 4631, 5151, 5324, 5384] := by decide +kernel
theorem k512_cms : placesOf 8 (· == .commit) = [381, 511, 877, 1455, 2033, 2611, 3189, 3767, 4287, 4807] := by decide +kernel
theorem k512_waits : waitsOf 8 = [(549, 1), (1219, 1), (1797, 1), (2375, 1), (2953, 1), (3531, 1), (4109, 1), (4629, 1), (5149, 1), (5322, 0)] := by decide +kernel
theorem k512_cpa : placesOf 8 (· == .cpa) = [351, 355, 359, 363, 367, 371, 375, 378, 481, 485, 489, 493, 497, 501, 505, 509, 846, 850, 854, 858, 864, 868, 872, 875, 1424, 1428, 1432, 1436, 1442, 1446, 1450, 1453, 2002, 2006, 2010, 2014, 2020, 2024, 2028, 2031, 2580, 2584, 2588, 2592, 2598, 2602, 2606, 2609, 3158, 3162, 3166, 3170, 3176, 3180, 3184, 3187, 3736, 3740, 3744, 3748, 3754, 3758, 3762, 3765] := by decide +kernel
theorem k512_end : endT 8 = 5588 := by decide +kernel

end Sol.TcAnyM
