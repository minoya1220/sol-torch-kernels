import Sol.TcAnyM.LdCondT
import Sol.TcAnyM.EpiTabT
import Sol.TcAnyM.StwM
import Sol.TcKS.GemmRmG
import Sol.WarpEnv
import Sol.TcAnyM.TabInvT
import Sol.Tc.LdMatrix
import Sol.Tc.Mma

/-! # The GEMM's valuation, for T tiles

As at K = 512: the values of the trace's warp items, by thread, from the launch and global memory.
The tables are the run's: the extended tensor-core tables `TLx M`. An `ldmatrix` row at key `(s, n)`
is the global value its copy brought: the copy of tile `tileK T s n`, chunk and owner `ldOC s`. A copy's
global address is its source term valued in the launch's own environment (`srcV`): what the address
is, numerically, is left to the launch's conditions. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.GridBridge

/-- The tile an `ldmatrix` at site `s`, occurrence `n`, reads (`T` tiles). -/
def tileK (T s n : Nat) : Nat :=
  if s = 614 ∨ s = 615 ∨ s = 619 ∨ s = 620 then (if n + 1 < T then n + 1 else n - 2) else n

/-- Copy `c`'s entry in the run's copy table. -/
def cpEnt (M T c : Nat) : Option (SymTerm × SymTerm × Int) :=
  match keyF T (pos_cp c) with
  | some (.cpa, s, some n) => (TLx M).cpa.lookup (s, n)
  | _ => none

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T T0 m : Nat)

/-- Copy `cp`'s global address for thread `o`: its source term in the launch's environment. -/
def srcV (o : Fin 128) (cp : Nat) : Nat :=
  match (cpEnt M T cp).bind fun e => e.2.1.evalVal (gridEnvV L 128 c o) M₀ with
  | some (.int z) => z.toNat
  | _ => 0

/-- The copy at place `q`'s global address for thread `o`. -/
def srcQ (o : Fin 128) (q : Nat) : Nat := srcV L M₀ c M T o (cntT (· == .cpa) T q)

/-- Column `col` of row `jj` of warp `w`'s `ldmatrix` at key `(s, n)`: the global value its copy brought.
The copy index is taken below `8 T`, so that every key, in the run or not, names one of the run's copies. -/
def rowV (s n w jj col : Nat) : Val 𝕜 :=
  let oc := ldOC s (w * 32 + jj)
  (M₀.load (srcV L M₀ c M T ⟨oc.1 % 128, Nat.mod_lt _ (by omega)⟩ ((8 * tileK T s n + oc.2) % (8 * T)) + 2 * col)
    .w16).getD (.int 0)

/-- Thread `i`'s `j`-th `ldmatrix` result at key `(s, n)`. -/
def ldmV (i s j n : Nat) : Val 𝕜 := Sol.Tc.ldx4Val (rowV L M₀ c M T s n (i / 32)) (i % 32) j

/-- The first layer's warp items of thread `i`: the shuffle (0), the rows, the tid-only items, the
copies' items. -/
def w0 (i : Fin 128) (s p : Nat) : Option (Val 𝕜) :=
  if s = Sol.TcKS.GemmRun.shflSite ∧ p ≤ 1 then some (.int 0)
  else if p % 16 = 4 then some (ldmV L M₀ c M T i.val s (p / 16 % 16) (p / 256))
  else if p % 16 = 5 ∧ p / 16 % 16 = 0 then
    ((TLx M).ldm.lookup (s, p / 256)).bind fun A => (evalTidOnly i.val A).map .int
  else if p % 16 = 10 ∧ p / 16 % 16 = 0 then
    ((TLx M).cpa.lookup (s, p / 256)).bind fun x => (evalTidOnly i.val x.1).map .int
  else if p % 16 = 11 ∧ p / 16 % 16 = 0 then
    ((TLx M).cpa.lookup (s, p / 256)).bind fun x => x.2.1.evalVal (gridEnvV L 128 c i) M₀
  else if p % 16 = 12 ∧ p / 16 % 16 = 0 then ((TLx M).cpa.lookup (s, p / 256)).map fun x => .int x.2.2
  else none

/-- The first layer: the warp items at depth 0 from `w0`, the rest the launch's. -/
def E0 (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p mm => if mm = 0 then w0 L M₀ c M T i s p else none
  | _ => gridEnvV L 128 c i v

/-- The recorded term of an `mma` operand item (`7`: A, `8`: B, `9`: C). -/
def opTerm (role j : Nat) (x : List SymTerm × List SymTerm × List SymTerm) : Option SymTerm :=
  if role = 7 then x.1[j]? else if role = 8 then x.2.1[j]? else x.2.2[j]?

/-- The second layer: the `mma` operands, as their terms value them in the first. -/
def E1 (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 7 ∨ p % 16 = 8 ∨ p % 16 = 9 then
      (((TLx M).mma.lookup (s, p / 256)).bind (opTerm (p % 16) (p / 16 % 16))).bind fun t =>
        t.evalVal (E0 L M₀ c M T i) M₀
    else E0 L M₀ c M T i v
  | _ => E0 L M₀ c M T i v

/-- Lane `l` (modulo 32) of thread `i`'s warp. -/
def laneOf (i : Fin 128) (l : Nat) : Fin 128 := ⟨i.val / 32 * 32 + l % 32, by omega⟩

/-- The real a value of a format decodes to (0 if none). -/
def realOf (x : Option (ExtReal 𝕜)) : 𝕜 := (x.bind ExtReal.toReal?).getD 0

def fragA (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (e % 2 = 1))
    ((E1 L M₀ c M T (laneOf i l) (tcVar s 7 (e / 2) n)).getD (.int 0)))
def fragB (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (PtxSem.Semantics.Tc.elemOfCell .bf16 (decide (e % 2 = 1))
    ((E1 L M₀ c M T (laneOf i l) (tcVar s 8 (e / 2) n)).getD (.int 0)))
def fragC (i : Fin 128) (s n l e : Nat) : 𝕜 :=
  realOf (FP.ofVal .fp32 ((E1 L M₀ c M T (laneOf i l) (tcVar s 9 e n)).getD (.int 0)))

/-- The main loop's valuation: the products on top of the second layer. -/
def envP (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 6 then
      some (.num .fp32 ((Sol.Tc.mmaAcc (fragA L M₀ c M T i s (p / 256)) (fragB L M₀ c M T i s (p / 256))
        (fragC L M₀ c M T i s (p / 256)) (i.val % 32) (p / 16 % 16) : 𝕜) : ExtReal 𝕜))
    else E1 L M₀ c M T i v
  | _ => E1 L M₀ c M T i v


/-- The value thread `i` stores at epilogue site `s`: the drain's store table's operand term (its
chains extended `m` multiples), valued by the main loop's valuation. -/
def stwV (i : Fin 128) (s : Nat) : Option (Val 𝕜) :=
  ((stwExt m (stwOf T0)).lookup s).bind fun x => x.2.evalVal (envP L M₀ c M T i) M₀

/-- The epilogue's items: the stores' addresses (`3, 1`) and values (`3, 0`), the loads' addresses
(`2, 1`), and each load element (`2, 2 + j`), the half of the stored pair it reads, from the store
`wrTT` names. -/
def epiV (i : Fin 128) (s p mm : Nat) : Option (Val 𝕜) :=
  if p = 3 ∧ mm = 1 then ((stwExt m (stwOf T0)).lookup s).bind fun x => (evalTidOnly i.val x.1).map .int
  else if p = 3 ∧ mm = 0 then stwV L M₀ c M T T0 m i s
  else if p = 2 ∧ mm = 1 then (TL.ldv.lookup s).bind fun A => (evalTidOnly i.val A).map .int
  else if p = 2 ∧ 2 ≤ mm ∧ mm < 6 ∧ 749 ≤ s ∧ s < 757 then
    (stwV L M₀ c M T T0 m ⟨wrTT.getD (32 * i.val + 4 * (s - 749) + (mm - 2)) 0 / 16 % 128, Nat.mod_lt _ (by omega)⟩
      (711 + wrTT.getD (32 * i.val + 4 * (s - 749) + (mm - 2)) 0 % 16)).bind
      (Val.partAt 1 ((ldAT i.val s + 4 * (mm - 2)) % 8 / 4))
  else none

/-- The valuation: the epilogue's items on top of the main loop's. -/
def envT (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p mm => if p = 2 ∨ p = 3 then epiV L M₀ c M T T0 m i s p mm else envP L M₀ c M T i v
  | _ => envP L M₀ c M T i v


/-! ## The items' values -/

theorem envT_P (i : Fin 128) (s p mm : Nat) (hp : p ≠ 2 ∧ p ≠ 3) :
    envT L M₀ c M T T0 m i (.warpValue s p mm) = envP L M₀ c M T i (.warpValue s p mm) := by
  simp only [envT]; rw [if_neg (by omega)]

theorem envT_tcP (i : Fin 128) (s role j n : Nat) (hr : 4 ≤ role) :
    envT L M₀ c M T T0 m i (tcVar s role j n) = envP L M₀ c M T i (tcVar s role j n) :=
  envT_P L M₀ c M T T0 m i _ _ _ (by omega)

theorem envT_epi (i : Fin 128) (s p mm : Nat) (hp : p = 2 ∨ p = 3) :
    envT L M₀ c M T T0 m i (.warpValue s p mm) = epiV L M₀ c M T T0 m i s p mm := by
  simp only [envT]; rw [if_pos hp]

/-! ## The items' values -/

theorem tcVar_p (role j n : Nat) (hr : role < 16) (hj : j < 16) :
    (role + 16 * j + 256 * n) % 16 = role ∧ (role + 16 * j + 256 * n) / 16 % 16 = j ∧
      (role + 16 * j + 256 * n) / 256 = n := by omega

theorem envT_nonwarp (i : Fin 128) (v : Var) (hv : ∀ s p mm, v ≠ .warpValue s p mm) :
    envT L M₀ c M T T0 m i v = gridEnvV L 128 c i v := by
  cases v <;> first | (exact absurd rfl (hv _ _ _)) | rfl

theorem envT_shfl (i : Fin 128) : envT L M₀ c M T T0 m i (.warpValue Sol.TcKS.GemmRun.shflSite 0 0) = some (.int 0) := by
  rw [envT_P L M₀ c M T T0 m i _ _ _ (by omega)]
  simp [envP, E1, E0, w0]

theorem envT_ldm (i : Fin 128) (s j n : Nat) (hj : j < 16) :
    envT L M₀ c M T T0 m i (tcVar s 4 j n) = some (ldmV L M₀ c M T i.val s j n) := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 4 j n (by omega) hj
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, E0, w0, h1, h2, h3]
  have : ¬ (s = Sol.TcKS.GemmRun.shflSite ∧ 4 + 16 * j + 256 * n ≤ 1) := by omega
  simp [this]

theorem envT_ldmAddr (i : Fin 128) (s n : Nat) :
    envT L M₀ c M T T0 m i (tcVar s 5 0 n) = ((TLx M).ldm.lookup (s, n)).bind fun A => (evalTidOnly i.val A).map .int := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 5 0 n (by omega) (by omega)
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, E0, w0, h1, h2, h3]
  have : ¬ (s = Sol.TcKS.GemmRun.shflSite ∧ 5 + 16 * 0 + 256 * n ≤ 1) := by omega
  simp [this]

theorem envT_tid (i : Fin 128) : envT L M₀ c M T T0 m i .tid = some (.int i.val) := by
  rw [envT_nonwarp L M₀ c M T T0 m i _ (by intros; simp)]; rfl

theorem envT_tc0 (i : Fin 128) (s role n : Nat) (hr : 4 < role) (hr16 : role < 16) (h6 : role ≠ 6)
    (h7 : role ≠ 7) (h8 : role ≠ 8) (h9 : role ≠ 9) :
    envT L M₀ c M T T0 m i (tcVar s role 0 n) = w0 L M₀ c M T i s (role + 256 * n) := by
  obtain ⟨h1, -, -⟩ := tcVar_p role 0 n hr16 (by omega)
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ (by omega)]
  simp only [tcVar, Nat.mul_zero, Nat.add_zero] at h1 ⊢
  simp only [envP, E1, E0, h1]
  simp [h6, h7, h8, h9]

theorem envT_cpa (i : Fin 128) (s n : Nat) :
    envT L M₀ c M T T0 m i (tcVar s 10 0 n) = ((TLx M).cpa.lookup (s, n)).bind (fun x => (evalTidOnly i.val x.1).map .int) ∧
    envT L M₀ c M T T0 m i (tcVar s 11 0 n) =
      ((TLx M).cpa.lookup (s, n)).bind (fun x => x.2.1.evalVal (gridEnvV L 128 c i) M₀) ∧
    envT L M₀ c M T T0 m i (tcVar s 12 0 n) = ((TLx M).cpa.lookup (s, n)).map (fun x => .int x.2.2) := by
  rw [envT_tc0 L M₀ c M T T0 m i s 10 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    envT_tc0 L M₀ c M T T0 m i s 11 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    envT_tc0 L M₀ c M T T0 m i s 12 n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;>
  · have : ¬ (s = Sol.TcKS.GemmRun.shflSite ∧ 10 + 256 * n ≤ 1) := by omega
    simp only [w0]
    simp [show (10 + 256 * n) % 16 = 10 by omega, show (10 + 256 * n) / 16 % 16 = 0 by omega,
      show (10 + 256 * n) / 256 = n by omega, show (11 + 256 * n) % 16 = 11 by omega,
      show (11 + 256 * n) / 16 % 16 = 0 by omega, show (11 + 256 * n) / 256 = n by omega,
      show (12 + 256 * n) % 16 = 12 by omega, show (12 + 256 * n) / 16 % 16 = 0 by omega,
      show (12 + 256 * n) / 256 = n by omega, show ¬ (10 + 256 * n ≤ 1) by omega,
      show ¬ (11 + 256 * n ≤ 1) by omega, show ¬ (12 + 256 * n ≤ 1) by omega]

/-- The copy table's entries: a tid-only shared address the trip shift leaves alone, and a global
address term reading no warp value and no environment-dependent function. -/
def cpaP (e : SymTerm × SymTerm × Int) : Prop :=
  isTidOnlyIntTerm e.1 = true ∧ rn (ρL 768) e.1 = e.1 ∧ e.2.1.mentions isWarpV = false ∧ Sol.WarpEnv.envFreeT e.2.1 = true

def cpaBaseOK : Bool := TL.cpa.all fun e => isTidOnlyIntTerm e.2.1 && symTermEq (rn (ρL 768) e.2.1) e.2.1 &&
  !e.2.2.1.mentions isWarpV && Sol.WarpEnv.envFreeT e.2.2.1

set_option maxRecDepth 100000 in
theorem cpaBaseOK_ok : cpaBaseOK = true := by decide +kernel

theorem cpaX_P {key : Nat × Nat} {e : SymTerm × SymTerm × Int} (h : (TLx M).cpa.lookup key = some e) : cpaP e := by
  refine genTab_inv (P := cpaP) (fun e he => ?_) (fun v v' hv hs => ?_) h
  · have := List.all_eq_true.mp cpaBaseOK_ok e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, (symTermEq_iff _ _).mp this.1.1.2, this.1.2, this.2⟩
  · obtain ⟨D, S, z⟩ := v
    obtain ⟨h1, h2, h3, h4⟩ := hv
    simp only [cpaSh] at hs
    cases hS : shiftS S with
    | none => rw [hS] at hs; cases hs
    | some S' =>
      rw [hS] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      unfold shiftS at hS
      split at hS
      · rename_i t X cc
        simp only [Option.some.injEq] at hS
        subst hS
        simp only [SymTerm.mentions, Bool.or_eq_false_iff] at h3
        simp only [Sol.WarpEnv.envFreeT, Bool.and_eq_true] at h4
        refine ⟨by rw [h2]; exact h1, by rw [h2, h2], ?_, ?_⟩
        · simp only [SymTerm.mentions, rn_noWarp (ρL_noWarp 768) h3.1, h3.1, Bool.or_false]
        · simp only [Sol.WarpEnv.envFreeT, rn_noWarp (ρL_noWarp 768) h3.1, h4.1.1, h4.1.2, Bool.and_self]
      · cases hS

theorem evalVal_noWarp {e₁ e₂ : Var → Option (Val 𝕜)} (h : ∀ v, isWarpV v = false → e₁ v = e₂ v) {t : SymTerm}
    (hf : Sol.WarpEnv.envFreeT t = true) (hm : t.mentions isWarpV = false) : t.evalVal e₁ M₀ = t.evalVal e₂ M₀ :=
  Sol.WarpEnv.evalVal_congr_P M₀ h t hf hm

/-- The copy items as the trace checker takes them (`hcpaT`). -/
theorem envT_cpaT (i : Fin 128) (key : Nat × Nat) (Dt St : SymTerm) (z : Int)
    (h : (TLx M).cpa.lookup key = some (Dt, St, z)) :
    Dt.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 10 0 key.2) ∧
    St.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 11 0 key.2) ∧
    envT L M₀ c M T T0 m i (tcVar key.1 12 0 key.2) = some (.int z) := by
  obtain ⟨hD, -, hm, hf⟩ := cpaX_P M h
  obtain ⟨h10, h11, h12⟩ := envT_cpa L M₀ c M T T0 m i key.1 key.2
  rw [h10, h11, h12, h, evalVal_of_isTidOnly (envT_tid L M₀ c M T T0 m i) hD]
  refine ⟨by simp, ?_, by simp⟩
  simp only [Option.bind_some]
  exact evalVal_noWarp M₀ (fun v hv => envT_nonwarp L M₀ c M T T0 m i v (by
    intro s p mm he; rw [he] at hv; simp [isWarpV] at hv)) hf hm

/-- The row addresses: tid-only, left alone by the trip shift. -/
def ldmBaseOK : Bool := TL.ldm.all fun e => isTidOnlyIntTerm e.2 && symTermEq (rn (ρL 768) e.2) e.2

set_option maxRecDepth 100000 in
theorem ldmBaseOK_ok : ldmBaseOK = true := by decide +kernel

theorem ldmX_P {key : Nat × Nat} {A : SymTerm} (h : (TLx M).ldm.lookup key = some A) :
    isTidOnlyIntTerm A = true ∧ rn (ρL 768) A = A := by
  refine genTab_inv (P := fun A => isTidOnlyIntTerm A = true ∧ rn (ρL 768) A = A) (fun e he => ?_)
    (fun v v' hv hs => ?_) h
  · have := List.all_eq_true.mp ldmBaseOK_ok e he
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1, (symTermEq_iff _ _).mp this.2⟩
  · simp only [ldmSh, Option.some.injEq] at hs
    rw [← hs, hv.2]; exact hv

/-- The rows' addresses as the trace checker takes them (`hldmT`). -/
theorem envT_ldmT (i : Fin 128) (key : Nat × Nat) (A : SymTerm) (h : (TLx M).ldm.lookup key = some A) :
    A.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 5 0 key.2) := by
  have hA := (ldmX_P M h).1
  rw [envT_ldmAddr, h, evalVal_of_isTidOnly (envT_tid L M₀ c M T T0 m i) hA]
  simp

/-- The shuffle's operand item. -/
theorem envT_shflOp (i : Fin 128) : envT L M₀ c M T T0 m i (.warpValue Sol.TcKS.GemmRun.shflSite 1 0) = some (.int 0) := by
  rw [envT_P L M₀ c M T T0 m i _ _ _ (by omega)]
  simp [envP, E1, E0, w0]

/-! ## The `mma` operands -/

/-- The items of the second layer and above. -/
def P1 : Var → Bool
  | .warpValue _ p 0 => p = 2 || p = 3 || p % 16 = 6 || p % 16 = 7 || p % 16 = 8 || p % 16 = 9
  | .warpValue _ p _ => p = 2 || p = 3
  | _ => false

/-- An `mma` entry: at most four operands of each kind, reading no environment-dependent function and
none of the second layer's items. -/
def mmaP (e : List SymTerm × List SymTerm × List SymTerm) : Prop :=
  e.1.length ≤ 4 ∧ e.2.1.length ≤ 4 ∧ e.2.2.length ≤ 4 ∧
    ∀ t ∈ e.1 ++ e.2.1 ++ e.2.2, Sol.WarpEnv.envFreeT t = true ∧ t.mentions P1 = false

def mmaBaseOK : Bool := TL.mma.all fun (_, As, Bs, Cs) => decide (As.length ≤ 4) && decide (Bs.length ≤ 4) &&
  decide (Cs.length ≤ 4) && (As ++ Bs ++ Cs).all fun t => Sol.WarpEnv.envFreeT t && !t.mentions P1

set_option maxRecDepth 100000 in
theorem mmaBaseOK_ok : mmaBaseOK = true := by decide +kernel

theorem P1_ρL (v : Var) : P1 (ρL 768 v) = P1 v := by
  cases v with
  | warpValue s p mm =>
    simp only [ρL]
    by_cases hm : movedW s p
    · simp only [hm, if_true]
      unfold movedW at hm
      have h1 : p + 768 ≠ 2 := by omega
      have h2 : p + 768 ≠ 3 := by omega
      have h3 : p ≠ 2 := by omega
      have h4 : p ≠ 3 := by omega
      have h5 : (p + 768) % 16 = p % 16 := by omega
      cases mm <;> simp only [P1, h1, h2, h3, h4, h5, decide_false, Bool.false_or]
    · simp [hm]
  | _ => rfl

theorem mmaX_P {key : Nat × Nat} {e : List SymTerm × List SymTerm × List SymTerm}
    (h : (TLx M).mma.lookup key = some e) : mmaP e := by
  refine genTab_inv (P := mmaP) (fun e he => ?_) (fun v v' hv hs => ?_) h
  · have := List.all_eq_true.mp mmaBaseOK_ok e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · obtain ⟨As, Bs, Cs⟩ := v
    simp only [mmaSh, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2, h3, h4⟩ := hv
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ : ∃ t0, t0 ∈ As ++ Bs ++ Cs ∧ rn (ρL 768) t0 = t := by
      rcases ht with (⟨t0, h, e⟩ | ⟨t0, h, e⟩) | ⟨t0, h, e⟩ <;> exact ⟨t0, by simp [h], e⟩
    obtain ⟨hf, hm⟩ := h4 t0 ht0
    refine ⟨by rw [envFreeT_rn]; exact hf, ?_⟩
    rw [mentions_rn, mentions_congr (fun v => P1_ρL v)]; exact hm

theorem envT_E0 (i : Fin 128) (v : Var) (hv : P1 v = false) : envT L M₀ c M T T0 m i v = E0 L M₀ c M T i v := by
  cases v with
  | warpValue s p mm =>
    rcases Nat.eq_zero_or_pos mm with rfl | hm
    · simp only [P1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hv
      obtain ⟨⟨⟨⟨⟨h2, h3⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hv
      rw [envT_P L M₀ c M T T0 m i _ _ _ ⟨h2, h3⟩]
      simp [envP, E1, h6, h7, h8, h9]
    · have : mm ≠ 0 := by omega
      cases mm with
      | zero => omega
      | succ mm =>
        simp only [P1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hv
        rw [envT_P L M₀ c M T T0 m i _ _ _ hv]
        simp [envP, E1]
  | _ => rfl

theorem envT_mmaOp (i : Fin 128) (s role j n : Nat) (hr : role = 7 ∨ role = 8 ∨ role = 9) (hj : j < 16) :
    envT L M₀ c M T T0 m i (tcVar s role j n) =
      (((TLx M).mma.lookup (s, n)).bind (opTerm role j)).bind fun t => t.evalVal (E0 L M₀ c M T i) M₀ := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p role j n (by omega) hj
  have h6 : role ≠ 6 := by omega
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ (by omega)]
  simp only [tcVar, envP, E1, h1, h2, h3, h6, if_false]
  simp [hr]

/-- The `mma` operands as the trace checker takes them (`hmmaT`). -/
theorem envT_mmaT (i : Fin 128) (key : Nat × Nat) (As Bs Cs : List SymTerm)
    (h : (TLx M).mma.lookup key = some (As, Bs, Cs)) :
    (∀ (j : Nat) t, As[j]? = some t → t.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 7 j key.2)) ∧
    (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 8 j key.2)) ∧
    (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (tcVar key.1 9 j key.2)) := by
  obtain ⟨hA, hB, hC, hts⟩ := mmaX_P M h
  simp only at hA hB hC hts
  have hcong : ∀ t, t ∈ As ++ Bs ++ Cs → t.evalVal (envT L M₀ c M T T0 m i) M₀ = t.evalVal (E0 L M₀ c M T i) M₀ := by
    intro t ht
    obtain ⟨he, hm⟩ := hts t ht
    exact Sol.WarpEnv.evalVal_congr_P M₀ (fun v hv => envT_E0 L M₀ c M T T0 m i v hv) t he hm
  refine ⟨fun j t hj => ?_, fun j t hj => ?_, fun j t hj => ?_⟩
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envT_mmaOp L M₀ c M T T0 m i _ 7 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, if_true, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envT_mmaOp L M₀ c M T T0 m i _ 8 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, show (8 : Nat) ≠ 7 by omega, if_false, if_true, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])
  · have hjl : j < 4 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    rw [envT_mmaOp L M₀ c M T T0 m i _ 9 j _ (by omega) (by omega), h]
    simp only [Option.bind_some, opTerm, show (9 : Nat) ≠ 7 by omega, show (9 : Nat) ≠ 8 by omega, if_false, hj]
    exact hcong t (by simp [List.mem_of_getElem? hj])

theorem envT_E1 (i : Fin 128) (s role j n : Nat) (hr : role < 16) (hj : j < 16) (h6 : role ≠ 6) (h4 : 4 ≤ role) :
    envT L M₀ c M T T0 m i (tcVar s role j n) = E1 L M₀ c M T i (tcVar s role j n) := by
  obtain ⟨h1, -, -⟩ := tcVar_p role j n hr hj
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ h4]
  simp only [tcVar, envP, h1, h6, if_false]

theorem envT_prod (i : Fin 128) (s j n : Nat) (hj : j < 16) :
    envT L M₀ c M T T0 m i (tcVar s 6 j n) = some (.num .fp32 ((Sol.Tc.mmaAcc (fragA L M₀ c M T i s n) (fragB L M₀ c M T i s n)
      (fragC L M₀ c M T i s n) (i.val % 32) j : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨h1, h2, h3⟩ := tcVar_p 6 j n (by omega) hj
  rw [envT_tcP L M₀ c M T T0 m i _ _ _ _ (by omega)]
  simp only [tcVar, envP, h1, h2, h3, if_true]

theorem laneOf_warp {i i' : Fin 128} (h : i.val / 32 = i'.val / 32) : laneOf i = laneOf i' := by
  funext l; simp only [laneOf, h]

theorem laneOf_self {i t : Fin 128} (h : t.val / 32 = i.val / 32) : laneOf i (t.val % 32) = t := by
  apply Fin.ext; simp only [laneOf]; omega

end Sol.TcAnyM.ThreadM
