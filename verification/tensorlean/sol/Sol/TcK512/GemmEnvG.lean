import Sol.TcK512.GemmReadG
import Sol.TcK512.GemmEpiTabG
import Sol.WarpEnv

/-! # The GEMM's valuation

The values of the trace's warp items, by thread, from the launch and global memory: the rows an
`ldmatrix` reads (from the copy that wrote each row, `GemmLdTab`), the tid-only addresses and sizes,
the `mma` operands as their recorded terms value them, and the products. -/

namespace Sol.TcK512.GemmEnvG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
  Sol.TcK512.GemmInvG Sol.TcK512.GemmAddrG Sol.TcK512.GemmEpiTabG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.GridBridge Sol.Tc.Poly

/-- The place index of `ldmatrix` key `(site, n)`. -/
def ldIdx (site n : Nat) : Nat := ldmPosL.findIdx fun k => keyAt k == (site, n)

def ldIdxOK : Bool := (List.range 132).all fun pi => ldIdx (keyAt (ldmPosL.getD pi 0)).1 (keyAt (ldmPosL.getD pi 0)).2 == pi

theorem ldIdxOK_ok : ldIdxOK = true := by decide +kernel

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

theorem envV_tcP (i : Fin 128) (s role j n : Nat) (hr : 4 ≤ role) :
    envV L M₀ c i (tcVar s role j n) = envP L M₀ c i (tcVar s role j n) :=
  envV_P L M₀ c i _ _ _ (by omega)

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

theorem envV_ldm (i : Fin 128) (s j n : Nat) (hj : j < 16) :
    envV L M₀ c i (tcVar s 4 j n) = some (ldmV (aOf L c) M₀ i.val s j n) := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 4 j n (by omega) hj
  rw [envV_tcP L M₀ c i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, E0, w0, h1, h2, h3]
  have : ¬ (s = shflSite ∧ 4 + 16 * j + 256 * n ≤ 1) := by omega
  simp [this]

theorem envV_ldmAddr (i : Fin 128) (s n : Nat) :
    envV L M₀ c i (tcVar s 5 0 n) = (ldmL.lookup (s, n)).bind fun A => (evalTidOnly i.val A).map .int := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 5 0 n (by omega) (by omega)
  rw [envV_tcP L M₀ c i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, E0, w0, h1, h2, h3]
  have : ¬ (s = shflSite ∧ 5 + 16 * 0 + 256 * n ≤ 1) := by omega
  simp [this]

theorem envV_tid (i : Fin 128) : envV L M₀ c i .tid = some (.int i.val) := by
  rw [envV_nonwarp L M₀ c i _ (by intros; simp)]; rfl

theorem envV_tc0 (i : Fin 128) (s role n : Nat) (hr : 4 < role) (hr16 : role < 16) (h6 : role ≠ 6)
    (h7 : role ≠ 7) (h8 : role ≠ 8) (h9 : role ≠ 9) :
    envV L M₀ c i (tcVar s role 0 n) = w0 (aOf L c) M₀ i.val s (role + 256 * n) := by
  obtain ⟨h1, -, -⟩ := tcVar_p role 0 n hr16 (by omega)
  rw [envV_tcP L M₀ c i _ _ _ _ (by omega)]
  simp only [tcVar, Nat.mul_zero, Nat.add_zero] at h1 ⊢
  simp only [envP, E1, E0, h1]
  simp [h6, h7, h8, h9]

theorem envV_cpa (i : Fin 128) (s n : Nat) :
    envV L M₀ c i (tcVar s 10 0 n) = (cpaL.lookup (s, n)).bind (fun x => (evalTidOnly i.val x.1).map .int) ∧
    envV L M₀ c i (tcVar s 11 0 n) =
      (cpaL.lookup (s, n)).bind (fun x => (pev (CT i.val) x.2.1).map fun q => .int (eval (aOf L c) q)) ∧
    envV L M₀ c i (tcVar s 12 0 n) = (cpaL.lookup (s, n)).map (fun x => .int x.2.2) := by
  rw [envV_tc0 L M₀ c i s 10 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    envV_tc0 L M₀ c i s 11 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    envV_tc0 L M₀ c i s 12 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;>
  · have : ¬ (s = shflSite ∧ 10 + 256 * n ≤ 1) := by omega
    simp only [w0]
    simp [show (10 + 256 * n) % 16 = 10 by omega, show (10 + 256 * n) / 16 % 16 = 0 by omega,
      show (10 + 256 * n) / 256 = n by omega, show (11 + 256 * n) % 16 = 11 by omega,
      show (11 + 256 * n) / 16 % 16 = 0 by omega, show (11 + 256 * n) / 256 = n by omega,
      show (12 + 256 * n) % 16 = 12 by omega, show (12 + 256 * n) / 16 % 16 = 0 by omega,
      show (12 + 256 * n) / 256 = n by omega, show ¬ (10 + 256 * n ≤ 1) by omega,
      show ¬ (11 + 256 * n ≤ 1) by omega, show ¬ (12 + 256 * n ≤ 1) by omega]

/-- The copy items as the trace checker takes them (`hcpaT`). -/
theorem envV_cpaT (ha : InB Bd (aOf L c))
    (i : Fin 128) (hce : Sol.ConcSound (ceG i.val (aOf L c)) (envV L M₀ c i) M₀)
    (key : Nat × Nat) (Dt St : SymTerm) (z : Int)
    (h : cpaL.lookup key = some (Dt, St, z)) :
    Dt.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 10 0 key.2) ∧
    St.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 11 0 key.2) ∧
    envV L M₀ c i (tcVar key.1 12 0 key.2) = some (.int z) := by
  obtain ⟨-, hD, hall⟩ := cpaL_entry h
  obtain ⟨-, ⟨p, hp, -, -⟩⟩ := hall i.val i.isLt
  obtain ⟨h10, h11, h12⟩ := envV_cpa L M₀ c i key.1 key.2
  rw [h10, h11, h12, h, evalVal_of_isTidOnly (envV_tid L M₀ c i) hD,
    evalV_of hce (pev_sound (good_CT i.val ha) St hp)]
  simp [hp]

/-- The rows' addresses as the trace checker takes them (`hldmT`). -/
theorem envV_ldmT (i : Fin 128) (key : Nat × Nat) (A : SymTerm) (h : ldmL.lookup key = some A) :
    A.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 5 0 key.2) := by
  have hA : isTidOnlyIntTerm A = true := by
    have := List.all_eq_true.mp ldmLOK_ok _ (lookup_mem h)
    simp only [Bool.and_eq_true] at this; exact this.1
  rw [envV_ldmAddr, h, evalVal_of_isTidOnly (envV_tid L M₀ c i) hA]
  simp

/-- The shuffle's operand item. -/
theorem envV_shflOp (i : Fin 128) : envV L M₀ c i (.warpValue shflSite 1 0) = some (.int 0) := by
  rw [envV_P L M₀ c i _ _ _ (by omega)]
  simp [envP, E1, E0, w0]

/-! ## The `mma` operands -/

/-- The items of the second layer and above. -/
def P1 : Var → Bool
  | .warpValue _ p 0 => p = 2 || p = 3 || p % 16 = 6 || p % 16 = 7 || p % 16 = 8 || p % 16 = 9
  | .warpValue _ p _ => p = 2 || p = 3
  | _ => false

/-- The recorded operand terms: at most four of each, reading no environment-dependent function and
none of the second layer's items. -/
def mmaLOK : Bool := mmaL.all fun (_, As, Bs, Cs) => decide (As.length ≤ 4) && decide (Bs.length ≤ 4) &&
  decide (Cs.length ≤ 4) && (As ++ Bs ++ Cs).all fun t => Sol.WarpEnv.envFreeT t && !t.mentions P1

set_option maxRecDepth 100000 in
theorem mmaLOK_ok : mmaLOK = true := by decide +kernel

theorem envV_E0 (i : Fin 128) (v : Var) (hv : P1 v = false) : envV L M₀ c i v = E0 L M₀ c i v := by
  cases v with
  | warpValue s p m =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [P1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hv
      obtain ⟨⟨⟨⟨⟨h2, h3⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hv
      rw [envV_P L M₀ c i _ _ _ ⟨h2, h3⟩]
      simp [envP, E1, h6, h7, h8, h9]
    · have : m ≠ 0 := by omega
      cases m with
      | zero => omega
      | succ m =>
        simp only [P1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hv
        rw [envV_P L M₀ c i _ _ _ hv]
        simp [envP, E1]
  | _ => rfl

theorem envV_mmaOp (i : Fin 128) (s role j n : Nat) (hr : role = 7 ∨ role = 8 ∨ role = 9) (hj : j < 16) :
    envV L M₀ c i (tcVar s role j n) =
      ((mmaL.lookup (s, n)).bind (opTerm role j)).bind fun t => t.evalVal (E0 L M₀ c i) M₀ := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p role j n (by omega) hj
  have h6 : role ≠ 6 := by omega
  rw [envV_tcP L M₀ c i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, h1, h2, h3, h6, if_false]
  simp [hr]

/-- The `mma` operands as the trace checker takes them (`hmmaT`). -/
theorem envV_mmaT (i : Fin 128) (key : Nat × Nat) (As Bs Cs : List SymTerm)
    (h : mmaL.lookup key = some (As, Bs, Cs)) :
    (∀ (j : Nat) t, As[j]? = some t → t.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 7 j key.2)) ∧
    (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 8 j key.2)) ∧
    (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal (envV L M₀ c i) M₀ = envV L M₀ c i (tcVar key.1 9 j key.2)) := by
  have hc := List.all_eq_true.mp mmaLOK_ok _ (lookup_mem h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hts⟩ := hc
  have hcong : ∀ t, t ∈ As ++ Bs ++ Cs → t.evalVal (envV L M₀ c i) M₀ = t.evalVal (E0 L M₀ c i) M₀ := by
    intro t ht
    obtain ⟨he, hm⟩ := hts t ht
    exact Sol.WarpEnv.evalVal_congr_P M₀ (fun v hv => envV_E0 L M₀ c i v hv) t he hm
  refine ⟨fun j t hj => ?_, fun j t hj => ?_, fun j t hj => ?_⟩
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envV_mmaOp L M₀ c i _ 7 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, if_true, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envV_mmaOp L M₀ c i _ 8 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envV_mmaOp L M₀ c i _ 9 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])

theorem envV_E1 (i : Fin 128) (s role j n : Nat) (hr : role < 16) (hj : j < 16) (h6 : role ≠ 6) (h4 : 4 ≤ role) :
    envV L M₀ c i (tcVar s role j n) = E1 L M₀ c i (tcVar s role j n) := by
  obtain ⟨h1, -, -⟩ := tcVar_p role j n hr hj
  rw [envV_tcP L M₀ c i _ _ _ _ h4]
  simp only [tcVar, envP, h1, h6, if_false]

theorem envV_prod (i : Fin 128) (s j n : Nat) (hj : j < 16) :
    envV L M₀ c i (tcVar s 6 j n) = some (.num .fp32 ((Sol.Tc.mmaAcc (fragA L M₀ c i s n) (fragB L M₀ c i s n)
      (fragC L M₀ c i s n) (i.val % 32) j : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 6 j n (by omega) hj
  rw [envV_tcP L M₀ c i _ _ _ _ (by omega)]
  simp only [tcVar, envP, h1, h2, h3, if_true]

theorem laneOf_warp {i i' : Fin 128} (h : i.val / 32 = i'.val / 32) : laneOf i = laneOf i' := by
  funext l; simp only [laneOf, h]

theorem laneOf_self {i t : Fin 128} (h : t.val / 32 = i.val / 32) : laneOf i (t.val % 32) = t := by
  apply Fin.ext; simp only [laneOf]; omega

end Sol.TcK512.GemmEnvG
