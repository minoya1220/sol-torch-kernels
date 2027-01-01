import Sol.Tc.GemmGridDefG

/-! # The full-tile launch's output writes

Each output write is 32-bit, unguarded and, by the checks on its recorded address, a 4-aligned cell of the CTA's C tile. -/

namespace Sol.Tc.GemmGridG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmPosG Sol.Tc.GemmInstrG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert
open Checks

variable [GK] [Checks]

theorem wrOK_ok (a : Nat) (ha : a < 4) : wrOK a = true ∧ srcRangeOK a = true := grid_ok a ha

/-- A step's writes come from a place with an instruction at its head. -/
theorem writes_mem {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    ∃ s gi rest r, gemmS k = some s ∧ s.cont = .instr gi :: rest ∧ iex s.regs gi = some r ∧ sw ∈ r.writes := by
  unfold writesAt at h
  rcases hs : gemmS k with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases ht : tstep iex decAllG s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only at h
  unfold tstep at ht
  split_ifs at ht
  split at ht
  case h_6 gi rest hc =>
    split at ht
    · cases ht
    unfold tinstr at ht
    rcases hie : iex s.regs gi with _ | r'
    · rw [hie] at ht; cases ht
    rw [hie] at ht
    simp only at ht
    split_ifs at ht <;>
      (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht
       exact ⟨s, gi, rest, r', rfl, hc, hie, h⟩)
  all_goals (repeat' split at ht)
  all_goals first
    | (cases ht; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht; simp [SymTc.nilRes] at h)

/-- Every write of the trace is one of the 16 output writes the check covered. -/
theorem write_out {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    ∃ l1 l2 l3 l4, wrList 896 = some l1 ∧ wrList 919 = some l2 ∧ wrList 942 = some l3 ∧ wrList 962 = some l4 ∧
      sw ∈ l1 ++ l2 ++ l3 ++ l4 := by
  obtain ⟨s, gi, rest, r, hs, hc, hie, hsw⟩ := writes_mem h
  obtain ⟨hk, htab, hmem, -⟩ := head_info hs hc
  have hw := iex_w hie hmem
  rcases hw with hw | ⟨t, w, a, vs, hgi⟩
  · rw [hw] at hsw; cases hsw
  have hok := (wrOK_ok 0 (by omega)).1
  unfold wrOK at hok
  rcases h1 : wrList 896 with _ | l1 <;> rcases h2 : wrList 919 with _ | l2 <;>
    rcases h3 : wrList 942 with _ | l3 <;> rcases h4 : wrList 962 with _ | l4 <;>
    simp only [h1, h2, h3, h4, Bool.false_eq_true] at hok
  refine ⟨l1, l2, l3, l4, rfl, rfl, rfl, rfl, ?_⟩
  have hok2 := stvPlOK_ok
  simp only [stvPlOK, Bool.and_eq_true, List.all_eq_true] at hok2
  have hsite := hok2.1 gi hmem
  rw [hgi] at hsite
  have hpl := hok2.2 k (List.mem_range.mpr hk)
  rw [htab] at hpl
  have hk4 : k = 578 * nT + 896 ∨ k = 578 * nT + 919 ∨ k = 578 * nT + 942 ∨ k = 578 * nT + 962 := by
    simp at hsite hpl; omega
  have key : ∀ j ≤ 964, ∀ l, wrList j = some l → k = 578 * nT + j → sw ∈ l := by
    intro j hj l hl hkm
    subst hkm
    rw [gemmS_late hj] at hs
    unfold wrList at hl
    rcases hcs : cstepN body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with _ | c
    · rw [hcs] at hs; cases hs
    rw [hcs, Option.bind_some] at hs
    simp only [hcs, hs, hc, hie, Option.map_some, Option.some.injEq] at hl
    rw [← hl]; exact hsw
  simp only [List.mem_append]
  rcases hk4 with h | h | h | h
  · exact .inl (.inl (.inl (key 896 (by decide) l1 h1 h)))
  · exact .inl (.inl (.inr (key 919 (by decide) l2 h2 h)))
  · exact .inl (.inr (key 942 (by decide) l3 h3 h))
  · exact .inr (key 962 (by decide) l4 h4 h)

set_option maxRecDepth 100000 in
/-- What the check says of one output write. -/
theorem out_facts {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} {k : Nat}
    (h : sw ∈ writesAt iex decAllG gemmS k) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ ∀ t < 128, ∃ p, pev (CT t) sw.addr = some p ∧ inC p = true := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : ∀ a < 4, wrCheck a (l1 ++ l2 ++ l3 ++ l4) = true := by
    intro a ha
    have h0 := (wrOK_ok a ha).1
    unfold wrOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  have hok0 := hok 0 (by omega)
  unfold wrCheck at hok0
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok0
  obtain ⟨_hlen, hall⟩ := hok0
  obtain ⟨⟨hw, hg⟩, -⟩ := hall sw hm
  refine ⟨hw, ?_, fun t ht => ?_⟩
  · split at hg
    · assumption
    · cases hg
  · have hk := hok (t / 32) (by omega)
    unfold wrCheck at hk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
    have hT := (hk.2 sw hm).2
    have := hT t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this

/-! ## The grid -/

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {pA pB pC : Nat}

open Sol.Tc.GemmEnvG Sol.Tc.GemmInstrG Sol.Tc.GemmLaunchG PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

theorem w_all_facts {i : Fin 128} {sw : SymGlobalWrite} (h : sw ∈ W_all i) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ ∀ t < 128, ∃ p, pev (CT t) sw.addr = some p ∧ inC p = true := by
  obtain ⟨k, hk⟩ := hWc_ok i sw h
  exact out_facts hk

section
variable (hF : LaunchG Lg pA pB pC)
include hF

theorem eval_mP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) mP = Lg.nctaid.x := by
  have := (dim3_pos_lt c.isLt).1
  simp only [mP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOf]; omega

theorem eval_nP (c : Fin Lg.nctaid.size) : eval (aOf Lg c) nP = Lg.nctaid.y := by
  have := (dim3_pos_lt c.isLt).2.1
  simp only [nP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_atom, Sol.Tc.Poly.eval_const, aOf]; omega

theorem eval_a4 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 4) = pA := by
  have h := intAt_of hF (off := 0) (w := .w64) (z := pA) rfl
  have := hF.pA16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a5 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 5) = pB := by
  have h := intAt_of hF (off := 32) (w := .w64) (z := pB) rfl
  have := hF.pB16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

theorem eval_a6 (c : Fin Lg.nctaid.size) : 16 * eval (aOf Lg c) (atom 6) = pC := by
  have h := intAt_of hF (off := 64) (w := .w64) (z := pC) rfl
  have := hF.pC16
  simp only [Sol.Tc.Poly.eval_atom, aOf, h, Option.getD_some]; omega

/-- The C tensor's bytes. -/
abbrev Cend : ℤ := pC + 8192 * Lg.nctaid.x * Lg.nctaid.y * Lg.nctaid.z

end

end Sol.Tc.GemmGridG
