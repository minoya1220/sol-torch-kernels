import Sol.TcAnyM.SrcExpT
import Sol.TcAnyM.AddrT

/-! # Copy `cp`'s global source, in closed form

Copy `cp` (of `8 T`) of thread `o` reads A when `cp % 8 < 4`, else B, at row `16 (cp % 4) + o / 8` of
its CTA's tile, bytes `16 (o % 8)` into column block `cp / 8`: `srcV_exact`. The row stride is `128 T`
bytes (`K = 64 T` bf16 values). -/

namespace Sol.TcAnyM.ThreadM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.GridBridge
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG Sol.Tc.SymTc Sol.Tc.Poly

/-- Copy `cp`'s site number and occurrence. -/
def cpIdx (cp : Nat) : Nat := if cp < 16 then cp else 16 + (cp - 16) % 8
def cpOcc (cp : Nat) : Nat := if cp < 16 then 0 else (cp - 16) / 8

def siteTabOK : Bool := (List.range 8).all fun ch =>
  cpSites.getD ch 0 == preCp0.getD ch 0 && cpSites.getD (8 + ch) 0 == preCp1.getD ch 0 &&
    cpSites.getD (16 + ch) 0 == loopCp.getD ch 0

theorem siteTabOK_ok : siteTabOK = true := by decide +kernel

theorem cp_key {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) :
    keyF T (pos_cp c) = some (.cpa, cpSites.getD (cpIdx c) 0, some (cpOcc c)) := by
  by_cases hc16 : c < 16
  · have hp := List.all_eq_true.mp preCpOK_ok c (List.mem_range.mpr hc16)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have hpos : pos_cp c = pre_cp.getD c 0 := by unfold pos_cp; simp [hc16]
    rw [hpos, keyF_lt hp.1, hp.2]
    have hs := List.all_eq_true.mp siteTabOK_ok (c % 8) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    simp only [cpIdx, cpOcc, hc16, ite_true, keyCp, cpSite]
    have h3 : c / 8 % 3 = c / 8 := Nat.mod_eq_of_lt (by omega)
    rw [h3]
    rcases (show c / 8 = 0 ∨ c / 8 = 1 by omega) with h | h
    · rw [h]; simp only [ite_true]
      have hc8 : c % 8 = c := by omega
      rw [hc8] at hs ⊢; rw [← hs.1.1]; rfl
    · rw [h]; simp only [show (1 : Nat) ≠ 0 by omega, ite_false, ite_true]
      rw [← hs.1.2, show 8 + c % 8 = c by omega]; rfl
  · set p := (c - 16) / 8 with hpdef
    set ch := (c - 16) % 8 with hchdef
    have hch : ch < 8 := Nat.mod_lt _ (by omega)
    have ht := List.all_eq_true.mp tripCpOK_ok ch (List.mem_range.mpr hch)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    have hT8 : n_cp T = 8 * T := rfl
    have hpos : pos_cp c = 846 + 578 * p + trip_cp.getD ch 0 := by
      unfold pos_cp; simp only [hc16, ite_false, hpdef, hchdef]
    have hs := List.all_eq_true.mp siteTabOK_ok ch (List.mem_range.mpr hch)
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [hpos, keyF_trip (by omega) (by unfold barLast; omega),
      show (846 + 578 * p + trip_cp.getD ch 0 - 846) % 578 = trip_cp.getD ch 0 by omega,
      show (846 + 578 * p + trip_cp.getD ch 0 - 846) / 578 = p by omega, ht.2]
    simp only [cpIdx, cpOcc, hc16, ite_false, ← hpdef, ← hchdef, hs.2, Option.map_some, Nat.zero_add]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M : Nat} (hM : Mroom M) (h9T : 9 ≤ T) (h4 : T ≤ 1000)
include hF hz h9 hok hsok hM h9T h4

/-- **Copy `cp`'s source**, for thread `o` of CTA `c`. -/
theorem srcV_exact (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128) {cp : Nat} (hcp : cp < n_cp T) :
    (srcV L M₀ c M T o cp : Int) = eval (aOfT L T c) (if cp % 8 < 4 then baseAT else baseBT) +
      (16 * (cp % 4 : Nat) + (o.val / 8 : Nat)) * (128 * T) + 16 * (o.val % 8 : Nat) + 128 * (cp / 8 : Nat) := by
  obtain ⟨s, n, D, S, z, hk, hl, -⟩ := cp_entry hM h9T h4 hcp
  rw [cp_key h9T hcp] at hk
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨-, rfl, hn⟩ := hk
  subst hn
  have hidx : cpIdx cp < 24 := by unfold cpIdx; split <;> omega
  have hn : cpOcc cp ≤ Nmx := by unfold cpOcc Nmx n_cp at *; split <;> omega
  have hx := srcInvX hok hsok hl hn o.val o.isLt (aOfT L T c) (inB_box hF hz h9 c)
  simp only at hx
  have hce := conc_okT hF M₀ c M 9 1 o
  have hv := evalV_of hce hx
  obtain ⟨-, -, hmw, hf⟩ := cpaX_P M hl
  have hgr : S.evalVal (gridEnvV L 128 c o) M₀ = some (.int (eval (aOfT L T c) (Qof o.val (cpSites.getD (cpIdx cp) 0)) +
      128 * (cpOcc cp : Nat))) := by
    rw [← hv]
    exact (evalVal_noWarp M₀ (fun v hv => envT_nonwarp L M₀ c M T 9 1 o v (by
      intro s p mm he; rw [he] at hv; simp [isWarpV] at hv)) hf hmw).symm
  obtain ⟨v0, -, h0, -⟩ : ∃ v, S.eval (ceG o.val (aOfT L T c)) = some v ∧ 0 ≤ v ∧ True := by
    obtain ⟨hA, -, -⟩ := cpaInvX hok hl hn
    obtain ⟨v, hv1, hv2, -⟩ := hA o.val o.isLt (aOfT L T c) (inB_box hF hz h9 c)
    exact ⟨v, hv1, hv2, trivial⟩
  have hpos : 0 ≤ eval (aOfT L T c) (Qof o.val (cpSites.getD (cpIdx cp) 0)) + 128 * (cpOcc cp : Nat) := by
    obtain ⟨hA, -, -⟩ := cpaInvX hok hl hn
    obtain ⟨v, hv1, hv2, -⟩ := hA o.val o.isLt (aOfT L T c) (inB_box hF hz h9 c)
    rw [hx] at hv1; cases hv1; exact hv2
  unfold srcV cpEnt
  rw [cp_key h9T hcp]
  simp only [hl, Option.bind_some, hgr]
  rw [Int.toNat_of_nonneg hpos, Qof_eval o.isLt hidx]
  have h93 : aOfT L T c 9 = (T : Int) - 3 := rfl
  have e1 : cpIdx cp % 8 = cp % 8 := by unfold cpIdx; split <;> omega
  have e2 : cpIdx cp % 4 = cp % 4 := by unfold cpIdx; split <;> omega
  have e3 : cpIdx cp / 8 + cpOcc cp = cp / 8 := by unfold cpIdx cpOcc; split <;> omega
  have e3' : ((cpIdx cp / 8 : Nat) : Int) + ((cpOcc cp : Nat) : Int) = ((cp / 8 : Nat) : Int) := by exact_mod_cast e3
  have e2' : ((cpIdx cp : Nat) : Int) % 4 = ((cp % 4 : Nat) : Int) := by omega
  unfold expQ
  rw [e1, e2']
  simp only [eval_add, eval_scale, eval_const, PT, eval_atom, h93]
  linear_combination 128 * e3'

end

end Sol.TcAnyM.ThreadM
