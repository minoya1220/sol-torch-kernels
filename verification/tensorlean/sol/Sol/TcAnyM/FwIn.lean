import Sol.TcAnyM.EventLitG

namespace Sol.TcAnyM

/-- The keyed places from `lo` up to `hi`. -/
def fwIn (ev : List (Nat × Kd × Nat × Option Nat)) (lo hi : Nat) : List (Nat × Kd × Nat × Option Nat) :=
  ev.filter fun p => lo ≤ p.1 && p.1 < hi

end Sol.TcAnyM
