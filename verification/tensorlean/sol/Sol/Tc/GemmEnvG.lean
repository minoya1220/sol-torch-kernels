import Sol.Tc.GemmReadG
import Sol.Tc.GemmEpiTabG
import Sol.WarpEnv

/-! # The GEMM's valuation

The values of the trace's warp items, by thread, from the launch and global memory: the rows an
`ldmatrix` reads (from the copy that wrote each row, `GemmLdTab`), the tid-only addresses and sizes,
the `mma` operands as their recorded terms value them, and the products. -/

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
  Sol.Tc.GemmInvG Sol.Tc.GemmAddrG Sol.Tc.GemmEpiTabG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.GridBridge Sol.Tc.Poly
open Checks

variable [GK] [Checks]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Column `c` of row `jj` of warp `w`'s `ldmatrix` at place index `pi`: the global value the
table's copy brought. -/
def rowV (a : Nat → Int) (M₀ : Mem 𝕜) (pi w jj c : Nat) : Val 𝕜 :=
  let e := ldEnt pi (w * 32 + jj)
  (M₀.load (srcN a e.1 (cpaPos.getD e.2 0) + 2 * c) .w16).getD (.int 0)

/-- Thread `i`'s `j`-th `ldmatrix` result at key `(site, n)`. -/
def ldmV (a : Nat → Int) (M₀ : Mem 𝕜) (i site j n : Nat) : Val 𝕜 :=
  ldx4Val (rowV a M₀ (ldIdx site n) (i / 32)) (i % 32) j

/-- The first layer's warp items of thread `i`: the shuffle (0), the rows, the tid-only items. -/
def w0 (a : Nat → Int) (M₀ : Mem 𝕜) (i s p : Nat) : Option (Val 𝕜) :=
  if s = shflSite ∧ p ≤ 1 then some (.int 0)
  else if p % 16 = 4 then some (ldmV a M₀ i s (p / 16 % 16) (p / 256))
  else if p % 16 = 5 ∧ p / 16 % 16 = 0 then (ldmL.lookup (s, p / 256)).bind fun A => (evalTidOnly i A).map .int
  else if p % 16 = 10 ∧ p / 16 % 16 = 0 then (cpaL.lookup (s, p / 256)).bind fun x => (evalTidOnly i x.1).map .int
  else if p % 16 = 11 ∧ p / 16 % 16 = 0 then
    (cpaL.lookup (s, p / 256)).bind fun x => (pev (CT i) x.2.1).map fun q => .int (eval a q)
  else if p % 16 = 12 ∧ p / 16 % 16 = 0 then (cpaL.lookup (s, p / 256)).map fun x => .int x.2.2
  else none

/-- The launch's symbol values for CTA `c`: its index, the tiles after it, the base addresses / 16,
its batch and the batches after it. -/
def aOf (L : Launch 𝕜) (c : Fin L.nctaid.size) : Nat → Int := fun j =>
  match j with
  | 0 => (L.nctaid.pos c.val).x
  | 1 => (L.nctaid.pos c.val).y
  | 2 => (L.nctaid.x : Int) - 1 - (L.nctaid.pos c.val).x
  | 3 => (L.nctaid.y : Int) - 1 - (L.nctaid.pos c.val).y
  | 4 => (MemRead.intAt? L.param 0 .w64).getD 0 / 16
  | 5 => (MemRead.intAt? L.param 32 .w64).getD 0 / 16
  | 6 => (MemRead.intAt? L.param 64 .w64).getD 0 / 16
  | 7 => (L.nctaid.pos c.val).z
  | 8 => (L.nctaid.z : Int) - 1 - (L.nctaid.pos c.val).z
  | _ => 0

variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

def E0 (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p m => if m = 0 then w0 (aOf L c) M₀ i.val s p else none
  | _ => gridEnvV L 128 c i v

/-- The recorded term of an `mma` operand item (`7`: A, `8`: B, `9`: C). -/
def opTerm (role j : Nat) (x : List SymTerm × List SymTerm × List SymTerm) : Option SymTerm :=
  if role = 7 then x.1[j]? else if role = 8 then x.2.1[j]? else x.2.2[j]?

/-- The second layer: the `mma` operands, as their terms value them in the first. -/
def E1 (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 7 ∨ p % 16 = 8 ∨ p % 16 = 9 then
      ((mmaL.lookup (s, p / 256)).bind (opTerm (p % 16) (p / 16 % 16))).bind fun t => t.evalVal (E0 L M₀ c i) M₀
    else E0 L M₀ c i v
  | _ => E0 L M₀ c i v

/-- Lane `l` (modulo 32) of thread `i`'s warp. -/
def laneOf (i : Fin 128) (l : Nat) : Fin 128 := ⟨i.val / 32 * 32 + l % 32, by omega⟩

/-- The real a value of a format decodes to (0 if none). -/
def realOf (x : Option (ExtReal 𝕜)) : 𝕜 := (x.bind ExtReal.toReal?).getD 0

/-- Thread `i`'s warp's A, B and C fragments at `mma` key `(s, n)`, by lane and element. -/
def fragA (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (e % 2 = 1)) ((E1 L M₀ c (laneOf i l) (tcVar s 7 (e / 2) n)).getD (.int 0)))

def fragB (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (e % 2 = 1)) ((E1 L M₀ c (laneOf i l) (tcVar s 8 (e / 2) n)).getD (.int 0)))

def fragC (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (FP.ofVal .fp32 ((E1 L M₀ c (laneOf i l) (tcVar s 9 e n)).getD (.int 0)))

/-- The main loop's valuation: the products on top of the second layer. -/
def envP (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 6 then
      some (.num .fp32 ((Sol.Tc.mmaAcc (fragA L M₀ c i s (p / 256)) (fragB L M₀ c i s (p / 256))
        (fragC L M₀ c i s (p / 256)) (i.val % 32) (p / 16 % 16) : 𝕜) : ExtReal 𝕜))
    else E1 L M₀ c i v
  | _ => E1 L M₀ c i v

/-- The value thread `i` stores at epilogue site `s`: the recorded operand term, valued by the
main loop's valuation. -/
def stwV (i : Fin 128) (s : Nat) : Option (Val 𝕜) :=
  (stwL.lookup s).bind fun x => x.2.evalVal (envP L M₀ c i) M₀

/-- The epilogue's items: the stores' addresses (`3, 1`) and values (`3, 0`), the loads' addresses
(`2, 1`), and each load element (`2, 2 + j`), the half of the stored pair it reads, from the store
`wrT` names. -/
def epiV (i : Fin 128) (s p m : Nat) : Option (Val 𝕜) :=
  if p = 3 ∧ m = 1 then (stwL.lookup s).bind fun x => (evalTidOnly i.val x.1).map .int
  else if p = 3 ∧ m = 0 then stwV L M₀ c i s
  else if p = 2 ∧ m = 1 then (ldvL.lookup s).bind fun A => (evalTidOnly i.val A).map .int
  else if p = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757 then
    (stwV L M₀ c ⟨wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 / 16 % 128, Nat.mod_lt _ (by omega)⟩
      (711 + wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 % 16)).bind
      (Val.partAt 1 ((ldA i.val s + 4 * (m - 2)) % 8 / 4))
  else none

/-- The valuation: the epilogue's items on top of the main loop's. -/
def envV (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p m => if p = 2 ∨ p = 3 then epiV L M₀ c i s p m else envP L M₀ c i v
  | _ => envP L M₀ c i v

theorem envV_P (i : Fin 128) (s p m : Nat) (hp : p ≠ 2 ∧ p ≠ 3) :
    envV L M₀ c i (.warpValue s p m) = envP L M₀ c i (.warpValue s p m) := by
  simp only [envV]; rw [if_neg (by omega)]

theorem envV_epi (i : Fin 128) (s p m : Nat) (hp : p = 2 ∨ p = 3) :
    envV L M₀ c i (.warpValue s p m) = epiV L M₀ c i s p m := by
  simp only [envV]; rw [if_pos hp]

/-! ## The items' values -/

theorem tcVar_p (role j n : Nat) (hr : role < 16) (hj : j < 16) :
    (role + 16 * j + 256 * n) % 16 = role ∧ (role + 16 * j + 256 * n) / 16 % 16 = j ∧
      (role + 16 * j + 256 * n) / 256 = n := by omega

theorem envV_nonwarp (i : Fin 128) (v : Var) (hv : ∀ s p m, v ≠ .warpValue s p m) :
    envV L M₀ c i v = gridEnvV L 128 c i v := by
  cases v <;> first | (exact absurd rfl (hv _ _ _)) | rfl

theorem envV_shfl (i : Fin 128) : envV L M₀ c i (.warpValue shflSite 0 0) = some (.int 0) := by
  rw [envV_P L M₀ c i _ _ _ (by omega)]
  simp [envP, E1, E0, w0]

theorem envV_tid (i : Fin 128) : envV L M₀ c i .tid = some (.int i.val) := by
  rw [envV_nonwarp L M₀ c i _ (by intros; simp)]; rfl

/-! ## The `mma` operands -/

theorem laneOf_warp {i i' : Fin 128} (h : i.val / 32 = i'.val / 32) : laneOf i = laneOf i' := by
  funext l; simp only [laneOf, h]

theorem laneOf_self {i t : Fin 128} (h : t.val / 32 = i.val / 32) : laneOf i (t.val % 32) = t := by
  apply Fin.ext; simp only [laneOf]; omega

end Sol.Tc.GemmEnvG
