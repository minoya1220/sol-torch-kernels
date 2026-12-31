import Sol.TcAnyM.PlaceM

/-! # What each place of the T-tile run runs

The kind of the head instruction at step `k` of the T-tile run, in closed form: the 16-tile run's at
`k` below step 2400; from step 2400 to the drain, the 16-tile run's at `2400 + (k - 2400) % 1734`
(trips 2 to 4 repeat every 1734 steps); in the drain, the `T0` drain's at `k - 4134 - 1734 m`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {M : Nat}

/-- The kinds of instruction the CTA argument tells apart. -/
inductive Kd where
  | bar | cpa | commit | wait (n : Nat) | ldm | mma | stvsh | stsh | ldvsh | stvg | other
  deriving DecidableEq, Repr

def kdOf : Instr → Kd
  | .bar .. => .bar
  | .cpAsync .. => .cpa
  | .cpAsyncCommit => .commit
  | .cpAsyncWait n => .wait n
  | .ldmatrix .. => .ldm
  | .mmaSync .. => .mma
  | .stv .shared .. => .stvsh
  | .st .shared .. => .stsh
  | .ldv .shared .. => .ldvsh
  | .stv .global .. => .stvg
  | _ => .other

/-- The kind of a state's head (`other` for a structural step or an exit). -/
def headKd (c : CSt) : Kd :=
  if c.exited then .other else
  match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => kdOf gi.instr
    | _ => .other
  | [] => .other

theorem headKd_crel {R : PureRegs → PureRegs → Prop} {a b : CSt} (h : CRel R a b) : headKd a = headKd b := by
  obtain ⟨h1, h2, -⟩ := h
  unfold headKd
  rw [h1, h2]

/-- The kind at step `k` of the T-tile run. -/
def kdT (M T T0 m k : Nat) : Option Kd := (runT M T T0 m k).map headKd

/-- Below step 4134: the 16-tile run's kind. -/
theorem kdT_pre {T T0 m k : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hk : k ≤ 4134) :
    kdT M T T0 m k = (rec16 k).map headKd := by
  obtain ⟨c, h1, h2⟩ := place_pre (M := M) (T0 := T0) (m := m) h9 h4 hk
  simp [kdT, h1, h2]

/-- From step 2400 to the drain: the kind repeats every 1734 steps. -/
theorem kdT_loop {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hk1 : 2400 ≤ k) (hk2 : k < 4134 + 1734 * m) :
    kdT M T T0 m k = (rec16 (2400 + (k - 2400) % 1734)).map headKd := by
  by_cases hk3 : k < 4134
  · rw [kdT_pre (by omega) (by omega) (by omega), show 2400 + (k - 2400) % 1734 = k by omega]
  · have hi1 : 1 ≤ (k - 2400) / 1734 := by omega
    have hi : (k - 2400) / 1734 ≤ m := by omega
    obtain ⟨c, c', h1, h2, hr⟩ := place_steady (M := M) hM hT0 hT h4 hi1 hi
      (j := (k - 2400) % 1734) (by omega)
    rw [show 2400 + 1734 * ((k - 2400) / 1734) + (k - 2400) % 1734 = k by omega] at h2
    simp [kdT, h1, h2, headKd_crel hr]

/-- The drain: the `T0` drain's kind. -/
theorem kdT_drain {T T0 m j : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hj : j ≤ nOf T0) :
    kdT M T T0 m (4134 + 1734 * m + j) = (recD T0 j).map headKd := by
  obtain ⟨c, c', h1, h2, hr⟩ := place_drain (M := M) hM hT0 hm hT h4 hj
  simp [kdT, h1, h2, headKd_crel hr]

end Sol.TcAnyM
