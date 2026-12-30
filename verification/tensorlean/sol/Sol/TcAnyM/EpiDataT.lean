import Sol.TcAnyM.LdDataT

/-! # The epilogue's data facts, for T tiles

The valuation's epilogue items against the stores and loads: the stores' addresses are 8-aligned and
8 bytes apart (`hstA_okT`, `hstD_okT`), and each load element reads, from the cell the invariant
keeps for the store `wrTT` names, the half of the stored pair the valuation gives it (`shl_dataT`).
The run's store table has the recorded stores' addresses (`stw_TL`), and the formula's places put
each store at `epiT + 2 si`, site `711 + si`, and each load after the last barrier. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.TcAnyM
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## The recorded store and load tables -/

theorem lookup_stwExt' {m : Nat} : ∀ {stw : List (Nat × SymTerm × SymTerm)} {s : Nat} {A V : SymTerm},
    (stwExt m stw).lookup s = some (A, V) → ∃ V0, stw.lookup s = some (A, V0)
  | [], s, A, V, h => by simp [stwExt] at h
  | (s', A', V') :: l, s, A, V, h => by
    simp only [stwExt, List.map_cons, List.lookup_cons] at h ⊢
    by_cases hs : s = s'
    · subst hs
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨V', h.1, rfl⟩
    · have : (s == s') = false := by simpa using hs
      simp only [this] at h ⊢
      exact lookup_stwExt' h

theorem lookup_addr_eq : ∀ {L L' : List (Nat × SymTerm × SymTerm)},
    L.map (fun e => (e.1, e.2.1)) = L'.map (fun e => (e.1, e.2.1)) → ∀ {s : Nat} {A V : SymTerm},
    L.lookup s = some (A, V) → ∃ V', L'.lookup s = some (A, V')
  | [], _, _, s, A, V, hl => by simp at hl
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | (s1, A1, V1) :: l, (s2, A2, V2) :: l', h, s, A, V, hl => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [List.lookup_cons] at hl ⊢
    by_cases hs : s = s1
    · subst hs
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl ⊢
      exact ⟨V2, hl.1, rfl⟩
    · have : (s == s1) = false := by simpa using hs
      simp only [this] at hl ⊢
      exact lookup_addr_eq h hl

theorem stwOf_addr {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) :
    (stwOf T0).map (fun e => (e.1, e.2.1)) = TL.stw.map (fun e => (e.1, e.2.1)) := by
  have h : stwAddrOK (stwOf T0) = true := by
    rcases hT0 with rfl | rfl | rfl
    · exact stwAddr9_ok
    · exact stwAddr10_ok
    · exact stwAddr11_ok
  exact stwAddrEq_sound h

/-- An entry of the run's store table has the recorded store's address. -/
theorem stw_TL {T0 m s : Nat} {A V : SymTerm} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11)
    (h : (stwExt m (stwOf T0)).lookup s = some (A, V)) : ∃ V0, TL.stw.lookup s = some (A, V0) := by
  obtain ⟨V1, h1⟩ := lookup_stwExt' h
  exact lookup_addr_eq (stwOf_addr hT0) h1

theorem stw_entryT {s : Nat} {A V : SymTerm} (h : TL.stw.lookup s = some (A, V)) :
    711 ≤ s ∧ s < 727 ∧ isTidOnlyIntTerm A = true ∧ ∀ t < 128, ∃ x, evalTidOnly t A = some x ∧ 0 ≤ x := by
  have hm := lookup_mem' h
  have hok := stwLOKT_ok
  simp only [stwLOKT, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hsites, hall⟩ := hok
  have hs : s ∈ TL.stw.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [hsites, List.mem_range'] at hs
  have := hall _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  refine ⟨by omega, by omega, this.1, fun t ht => ?_⟩
  have h2 := this.2 t ht
  split at h2
  · exact ⟨_, by assumption, of_decide_eq_true h2⟩
  · cases h2

theorem ldv_entryT {s : Nat} {A : SymTerm} (h : TL.ldv.lookup s = some A) :
    749 ≤ s ∧ s < 757 ∧ isTidOnlyIntTerm A = true ∧ ∀ t < 128, ∃ x, evalTidOnly t A = some x ∧ 0 ≤ x := by
  have hm := lookup_mem' h
  have hok := ldvLOKT_ok
  simp only [ldvLOKT, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hsites, hall⟩ := hok
  have hs : s ∈ TL.ldv.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [hsites, List.mem_range'] at hs
  have := hall _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  refine ⟨by omega, by omega, this.1, fun t ht => ?_⟩
  have h2 := this.2 t ht
  split at h2
  · exact ⟨_, by assumption, of_decide_eq_true h2⟩
  · cases h2

theorem stAT_of {t s : Nat} {A V : SymTerm} {x : Int} (h : TL.stw.lookup s = some (A, V))
    (he : evalTidOnly t A = some x) : stAT t s = x.toNat := by
  simp [stAT, h, he]

theorem ldAT_of {t s : Nat} {A : SymTerm} {x : Int} (h : TL.ldv.lookup s = some A)
    (he : evalTidOnly t A = some x) : ldAT t s = x.toNat := by
  simp [ldAT, h, he]

theorem st_alT {t s : Nat} (ht : t < 128) (h1 : 711 ≤ s) (h2 : s < 727) : stAT t s % 8 = 0 := by
  have := List.all_eq_true.mp stAlOKT_ok (16 * t + (s - 711)) (List.mem_range.mpr (by omega))
  rw [show (16 * t + (s - 711)) / 16 = t by omega, show 711 + (16 * t + (s - 711)) % 16 = s by omega] at this
  simpa using this

theorem stSlotLT_nodup : stSlotLT.Nodup := by
  have h := chainLt_pairwise _ stSlotsOKT_ok
  exact ((msort_perm 12 stSlotLT).nodup_iff).mp (h.imp (fun h => Nat.ne_of_lt h))

/-- Two stores of the epilogue, by different threads or at different sites, are 8 bytes apart. -/
theorem st_apartT {t t' s s' : Nat} (ht : t < 128) (ht' : t' < 128) (h1 : 711 ≤ s) (h2 : s < 727)
    (h1' : 711 ≤ s') (h2' : s' < 727) (hne : ¬ (t = t' ∧ s = s')) :
    stAT t s + 8 ≤ stAT t' s' ∨ stAT t' s' + 8 ≤ stAT t s := by
  have hl : stSlotLT.length = 2048 := by simp [stSlotLT]
  have hinj := (List.Nodup.getElem_inj_iff stSlotLT_nodup (i := 16 * t + (s - 711)) (j := 16 * t' + (s' - 711))
    (hi := by omega) (hj := by omega))
  simp only [stSlotLT, List.getElem_map, List.getElem_range] at hinj
  rw [show (16 * t + (s - 711)) / 16 = t by omega, show 711 + (16 * t + (s - 711)) % 16 = s by omega,
    show (16 * t' + (s' - 711)) / 16 = t' by omega, show 711 + (16 * t' + (s' - 711)) % 16 = s' by omega] at hinj
  have hd : stAT t s / 8 ≠ stAT t' s' / 8 := fun he => hne (by have := hinj.mp he; omega)
  have a1 := st_alT ht h1 h2
  have a2 := st_alT ht' h1' h2'
  omega

theorem wrChkT_at : ∀ (x : Nat) (l : List Nat), wrChkT x l = true → ∀ k (hk : k < l.length), wrAtT (x + k) l[k] = true
  | _, [], _, k, hk => by simp at hk
  | x, e :: l, h, k, hk => by
    simp only [wrChkT, Bool.and_eq_true] at h
    rcases k with _ | k
    · simpa using h.1
    · have := wrChkT_at (x + 1) l h.2 k (by simpa using hk)
      rw [show x + (k + 1) = x + 1 + k by omega]; simpa using this

theorem wr_okT (n : Nat) (hn : n < 8) : wrOKT n = true := by
  interval_cases n
  exacts [wrOKT_0, wrOKT_1, wrOKT_2, wrOKT_3, wrOKT_4, wrOKT_5, wrOKT_6, wrOKT_7]

/-- The store whose cell load element `j` of load `li` of thread `t` reads: `wrTT`'s entry. -/
theorem wr_atT {t li j : Nat} (ht : t < 128) (hl : li < 8) (hj : j < 4) :
    wrTT.getD (32 * t + 4 * li + j) 0 < 2048 ∧
      stAT (wrTT.getD (32 * t + 4 * li + j) 0 / 16) (711 + wrTT.getD (32 * t + 4 * li + j) 0 % 16) =
        (ldAT t (749 + li) + 4 * j) - (ldAT t (749 + li) + 4 * j) % 8 ∧
      (ldAT t (749 + li) + 4 * j) % 4 = 0 := by
  set x := 32 * t + 4 * li + j with hx
  have hlen : wrTT.length = 4096 := wrLenT_ok
  have hc := wrChkT_at _ _ (wr_okT (x / 512) (by omega)) (x % 512) (by simp; omega)
  have hidx : 512 * (x / 512) + x % 512 = x := by omega
  rw [hidx] at hc
  have hget : ((wrTT.drop (512 * (x / 512))).take 512)[x % 512]'(by simp; omega) = wrTT.getD x 0 := by
    simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
  rw [hget] at hc
  simp only [wrAtT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rw [show x / 32 = t by omega, show 749 + x / 4 % 8 = 749 + li by omega, show x % 4 = j by omega] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-! ## The stores' and loads' places -/

/-- The epilogue's places in the formula: stores at `epiT + 2 si` (sites `711 + si`), loads after the
last barrier (sites 749 to 756), and neither before the tail. -/
def epiPlOK : Bool :=
  (preTab.all fun e => e.2 != .stsh && e.2 != .ldvsh) && (tripTab.all fun e => e.2 != .stsh && e.2 != .ldvsh) &&
  (tailTab.all fun e => (e.2 != .stsh || decide (1241 ≤ e.1 ∧ e.1 ≤ 1271 ∧ e.1 % 2 = 1)) &&
    (e.2 != .ldvsh || decide (1317 ≤ e.1))) &&
  ((List.range 16).all fun si => tailTab.lookup (1241 + 2 * si) == some .stsh) &&
  ((List.range 16).all fun si => (tailK.lookup (1241 + 2 * si)).map (·.2.1) == some (711 + si)) &&
  (tailK.all fun e => e.2.1 != .ldvsh || decide (749 ≤ e.2.2.1 ∧ e.2.2.1 < 757))

theorem epiPlOK_ok : epiPlOK = true := by decide

theorem lookup_mem_kd {L : List (Nat × Kd)} {k : Nat} {kd : Kd} (h : L.lookup k = some kd) : (k, kd) ∈ L :=
  lookup_mem' h

/-- A store place: `epiT + 2 si`. -/
theorem st_placeT {T q : Nat} (h9 : 9 ≤ T) (h : kdT T q = .stsh) : ∃ si, si < 16 ∧ q = epiT T + 2 * si := by
  have hE := epiPlOK_ok
  simp only [epiPlOK, Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨⟨⟨⟨⟨hpre, htrip⟩, htail⟩, -⟩, -⟩, -⟩ := hE
  have hk : kdF T q = some .stsh := by
    unfold kdT at h
    cases hf : kdF T q with
    | none => rw [hf] at h; cases h
    | some kd => rw [hf] at h; simp only [Option.getD_some] at h; rw [h]
  unfold kdF at hk
  split at hk
  · have := hpre _ (lookup_mem_kd hk); simp at this
  split at hk
  · have := htrip _ (lookup_mem_kd hk); simp at this
  · have := htail _ (lookup_mem_kd hk)
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := this
    refine ⟨(q - barLast T - 1241) / 2, by omega, ?_⟩
    unfold epiT; omega

/-- A load place: after the last barrier. -/
theorem ld_placeT {T q : Nat} (h9 : 9 ≤ T) (h : kdF T q = some .ldvsh) : barLast T + 1317 ≤ q := by
  have hE := epiPlOK_ok
  simp only [epiPlOK, Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨⟨⟨⟨⟨hpre, htrip⟩, htail⟩, -⟩, -⟩, -⟩ := hE
  unfold kdF at h
  split at h
  · have := hpre _ (lookup_mem_kd h); simp at this
  split at h
  · have := htrip _ (lookup_mem_kd h); simp at this
  · have := htail _ (lookup_mem_kd h)
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    omega

theorem kdT_st {T si : Nat} (hsi : si < 16) : kdT T (epiT T + 2 * si) = .stsh := by
  have hE := epiPlOK_ok
  simp only [epiPlOK, Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨⟨⟨-, hst⟩, -⟩, -⟩ := hE
  have := hst si (List.mem_range.mpr hsi)
  simp only [beq_iff_eq] at this
  unfold kdT kdF epiT
  rw [if_neg (by unfold barLast; omega), if_neg (by omega), show barLast T + 1241 + 2 * si - barLast T = 1241 + 2 * si by omega,
    this]
  rfl

/-- After the last barrier the phase is the last. -/
theorem ph_lastT {T k : Nat} (h9 : 9 ≤ T) (h1 : barLast T + 1273 < k) (h2 : k ≤ endT T) : phT T k = n_bar T := by
  have hb3 : pos_bar T (n_bar T - 1) = barLast T + 1273 := by
    rw [show n_bar T - 1 = T + 3 by unfold n_bar; omega, pos_bar_tail h9 (j := 3) (by omega)]; simp [tail_bar]
  exact cntT_after (E := endT T) (fun _ _ a b => pos_bar_lt h9 a b) (fun _ h => pos_bar_end h9 h)
    (fun _ hk => kdF_bar h9 hk) (by unfold n_bar; omega) (by rw [hb3]; exact h1) h2

/-- Up to the last barrier the phase is below the last. -/
theorem ph_le_lastT {T k : Nat} (h9 : 9 ≤ T) (hk : k ≤ barLast T + 1273) : phT T k < n_bar T := by
  have hnb : n_bar T = T + 4 := by unfold n_bar; omega
  have hb3 : pos_bar T (T + 3) = barLast T + 1273 := by
    rw [pos_bar_tail h9 (j := 3) (by omega)]; simp [tail_bar]
  have hb2 : pos_bar T (T + 2) = barLast T + 1213 := by
    rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
  have hp : phT T (pos_bar T (T + 3)) = T + 3 :=
    ph_eq (p := T + 2) h9 (by omega) (by omega) (le_of_eq rfl)
  have := cntT_mono (· == .bar) T (show k ≤ pos_bar T (T + 3) by omega)
  unfold phT at hp
  unfold phT; omega

/-! ## The epilogue items' values -/

section Items
variable (Lg : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin Lg.nctaid.size) {M T T0 m : Nat}
  (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11)
include hT0

theorem envT_stAddrT {o : Fin 128} {s a : Nat}
    (h : envT Lg M₀ c M T T0 m o (.warpValue s 3 1) = some (.int a)) :
    711 ≤ s ∧ s < 727 ∧ stAT o.val s = a := by
  rw [envT_epi Lg M₀ c M T T0 m o s 3 1 (by omega)] at h
  simp only [epiV, and_self, if_true] at h
  rcases hl : (stwExt m (stwOf T0)).lookup s with _ | ⟨A, V⟩
  · rw [hl] at h; cases h
  rw [hl] at h
  simp only [Option.bind_some] at h
  rcases he : evalTidOnly o.val A with _ | x
  · rw [he] at h; cases h
  rw [he] at h
  simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at h
  obtain ⟨V0, h0⟩ := stw_TL hT0 hl
  obtain ⟨h1, h2, -⟩ := stw_entryT h0
  refine ⟨h1, h2, ?_⟩
  rw [stAT_of h0 he, h]; simp

omit hT0 in
theorem envT_stValT (o : Fin 128) (s : Nat) :
    envT Lg M₀ c M T T0 m o (.warpValue s 3 0) = stwV Lg M₀ c M T T0 m o s := by
  rw [envT_epi Lg M₀ c M T T0 m o s 3 0 (by omega)]
  simp [epiV]

omit hT0 in
theorem envT_ldElT (i : Fin 128) {s j : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (hj : j < 4) :
    envT Lg M₀ c M T T0 m i (.warpValue s 2 (2 + j)) =
      (stwV Lg M₀ c M T T0 m ⟨wrTT.getD (32 * i.val + 4 * (s - 749) + j) 0 / 16 % 128, Nat.mod_lt _ (by omega)⟩
        (711 + wrTT.getD (32 * i.val + 4 * (s - 749) + j) 0 % 16)).bind
        (Val.partAt 1 ((ldAT i.val s + 4 * j) % 8 / 4)) := by
  rw [envT_epi Lg M₀ c M T T0 m i s 2 (2 + j) (by omega)]
  simp only [epiV, true_and]
  rw [if_neg (show ¬ (2 + j = 1) by omega),
    if_pos (show 2 ≤ 2 + j ∧ 2 + j < 6 ∧ 749 ≤ s ∧ s < 757 by omega)]
  simp only [show 2 + j - 2 = j by omega]
  rw [if_neg (show ¬ ((2 : Nat) = 3 ∧ 2 + j = 1) by omega), if_neg (show ¬ ((2 : Nat) = 3 ∧ 2 + j = 0) by omega)]

/-- The valuation's store addresses are 8-aligned (`hstA`). -/
theorem hstA_okT (o : Fin 128) (q a : Nat) (_hq : q < endT T) (_hk : kdT T q = .stsh)
    (h : envT Lg M₀ c M T T0 m o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a)) : a % 8 = 0 := by
  obtain ⟨h1, h2, h3⟩ := envT_stAddrT Lg M₀ c hT0 h
  rw [← h3]; exact st_alT o.isLt h1 h2
end Items

section Site
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hM hT0 hm hT h4 in
/-- A store place's site, when it names a store: `711 + si`. -/
theorem stSite_of {si : Nat} (hsi : si < 16) (h1 : 711 ≤ stSiteT M T T0 m (epiT T + 2 * si)) :
    stSiteT M T T0 m (epiT T + 2 * si) = 711 + si := by
  have h9 : 9 ≤ T := by omega
  have hE := epiPlOK_ok
  simp only [epiPlOK, Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨⟨-, hsite⟩, -⟩ := hE
  have hs16 := hsite si (List.mem_range.mpr hsi)
  unfold stSiteT at h1 ⊢
  cases hs : gemmST M T T0 m (epiT T + 2 * si) with
  | none => rw [hs] at h1; simp at h1
  | some s =>
    rw [hs] at h1
    simp only at h1 ⊢
    cases hc : s.cont with
    | nil => rw [hc] at h1; simp at h1
    | cons st rest =>
      rw [hc] at h1
      cases st with
      | instr gi =>
        simp only at h1 ⊢
        have hinfo := head_info_T hM hT0 hm hT h4 hs hc
        have hkdF : kdF T (epiT T + 2 * si) = some .stsh := by
          have := kdT_st (T := T) hsi
          unfold kdT at this
          cases hf : kdF T (epiT T + 2 * si) with
          | none => rw [hf] at this; cases this
          | some kd => rw [hf] at this; simp only [Option.getD_some] at this; rw [this]
        have hkd : kdOf gi.instr = .stsh := ((hinfo.2.2 .stsh).mp hkdF).2.symm
        have hkey := key_state hM hT0 hm hT h4 hs hc (by rw [hkd]; decide)
        rw [keyF_tail (by unfold epiT barLast; omega),
          show epiT T + 2 * si - barLast T = 1241 + 2 * si by unfold epiT; omega] at hkey
        cases hx : tailK.lookup (1241 + 2 * si) with
        | none => rw [hx] at hkey; cases hkey
        | some x =>
          rw [hx] at hkey hs16
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at hkey hs16
          rw [← hkey.2.1, hs16]
      | _ => simp at h1

include hM hT0 hm hT h4 in
/-- The valuation's store addresses of two different stores are 8 bytes apart (`hstD`). -/
theorem hstD_okT (Lg : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin Lg.nctaid.size) (o o' : Fin 128) (q q' a a' : Nat)
    (_hq : q < endT T) (_hq' : q' < endT T) (hk : kdT T q = .stsh)
    (hk' : kdT T q' = .stsh) (hne : o = o' → q ≠ q')
    (h : envT Lg M₀ c M T T0 m o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a))
    (h' : envT Lg M₀ c M T T0 m o' (.warpValue (stSiteT M T T0 m q') 3 1) = some (.int a')) :
    a + 8 ≤ a' ∨ a' + 8 ≤ a := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨h1, h2, h3⟩ := envT_stAddrT Lg M₀ c hT0 h
  obtain ⟨h1', h2', h3'⟩ := envT_stAddrT Lg M₀ c hT0 h'
  obtain ⟨si, hsi, rfl⟩ := st_placeT h9 hk
  obtain ⟨si', hsi', rfl⟩ := st_placeT h9 hk'
  have e1 := stSite_of hM hT0 hm hT h4 hsi h1
  have e2 := stSite_of hM hT0 hm hT h4 hsi' h1'
  rw [← h3, ← h3']
  refine st_apartT o.isLt o'.isLt h1 h2 h1' h2' ?_
  rintro ⟨ho, hs⟩
  exact hne (Fin.ext ho) (by rw [e1, e2] at hs; omega)
end Site

/-! ## The shared loads -/

section Lds
open PtxSem.Symbolic.Reconstruct.StepVal

/-- No scalar `ld.shared`; every vector `ld.shared` loads four 32-bit elements. -/
def ldsOKT : Bool := (flat body).all fun g => match g.instr with
  | .ld .shared .. => false
  | .ldv .shared t _ ds _ => decide (t.width = .w32) && ds.length == 4
  | _ => true

theorem ldsOKT_ok : ldsOKT = true := by decide +kernel

theorem no_ldshT {g : GInstr} (hm : g ∈ flat body) {t : ITy} {d : Reg B32} {a : Address Space.shared.addrTy}
    (hg : g.instr = .ld .shared t .w32 d a) : False := by
  have := List.all_eq_true.mp ldsOKT_ok g hm
  rw [hg] at this; simp at this

theorem ldv_shapeT {g : GInstr} (hm : g ∈ flat body) {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} (hg : g.instr = .ldv .shared t .w32 ds a) : t.width = .w32 ∧ ds.length = 4 := by
  have := List.all_eq_true.mp ldsOKT_ok g hm
  rw [hg] at this; simpa using this

/-- A tid-only term that is integer-only for some variables is for `tid` alone. -/
theorem isIntOnly_tidT {d : Var → Bool} : ∀ {t : SymTerm}, isTidOnlyIntTerm t = true → isIntOnly d t = true →
    isIntOnly (fun v => v == .tid) t = true
  | .const _, _, _ => rfl
  | .unknown, h, _ => by simp [isTidOnlyIntTerm] at h
  | .var v, h, _ => by cases v <;> simp_all [isTidOnlyIntTerm, isIntOnly]
  | .app1 f a, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨hi.1, isIntOnly_tidT h.2 hi.2⟩
  | .app2 f a b, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨⟨hi.1.1, isIntOnly_tidT h.1.2 hi.1.2⟩, isIntOnly_tidT h.2 hi.2⟩
  | .app3 f a b c, h, hi => by
    simp only [isIntOnly, Bool.and_eq_true] at hi ⊢
    cases f <;> simp only [isTidOnlyIntTerm, Bool.and_eq_true] at h <;>
      first
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tidT h.1.1 hi.1.1.2⟩, isIntOnly_tidT h.1.2 hi.1.2⟩, isIntOnly_tidT h.2 hi.2⟩
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tidT h.1.1.2 hi.1.1.2⟩, isIntOnly_tidT h.1.2 hi.1.2⟩, isIntOnly_tidT h.2 hi.2⟩
      | simp at h

set_option maxRecDepth 20000 in
theorem iex_ldvT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} (hie : iexT M T0 m pr gi = some r) (hgi : gi.instr = .ldv .shared t .w32 ds a)
    (hg : gi.guard = none) :
    ∃ A, TL.ldv.lookup gi.site = some A ∧ isTotalInt (paramSpecIntVar Sol.TcKS.GemmRun.ps) (pr.addr a) = true ∧
      pr.addr a = A := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = true := by simp [isShvI, hg, hgi]
  unfold iexT iexC at hie
  simp only [pathExecT, h1, h2, Bool.false_eq_true, ↓reduceIte] at hie
  rw [shvCase.eq_def] at hie
  simp only [hg, hgi] at hie
  have hL : (TLy M (stwExt m (stwOf T0))).ldv = TL.ldv := rfl
  rw [hL] at hie
  rcases hA : TL.ldv.lookup gi.site with _ | A
  · rw [hA] at hie; cases hie
  · rw [hA] at hie
    simp only [bind, Option.bind] at hie
    split_ifs at hie with hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨A, rfl, hc.1, (symTermEq_iff _ _).mp hc.2⟩

theorem partAt_fitsT {w u : Val 𝕜} {h : Nat} (hf : w.IntFits .w64) (hp : w.partAt 1 h = some u) : u.IntFits .w32 := by
  cases w with
  | pair lo hi =>
    obtain ⟨hh, hhalf, hlo, hhi⟩ := hf
    simp only [Width.half?, Option.some.injEq] at hhalf
    subst hhalf
    simp only [Val.partAt] at hp
    split_ifs at hp with h1 h2 h3 <;> simp_all
  | int _ => simp [Val.partAt] at hp
  | num _ _ => simp [Val.partAt] at hp

section Shl
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- The epilogue's shared loads (`hshl`) for `T` tiles: each load element reads the half of the stored
pair the valuation gives it. -/
theorem shl_dataT (hcl : L.clustered = false) (s : SCTAConfig 𝕜 128) (i : Fin 128)
    (hP : PInvT L (envT Lg M₀ c M T T0 m) M₀ W_all src dst M T T0 m s.threads s.sh.toCTALocal)
    (hrun : (s.threads i).th.status = .running) (gi : GInstr) (k : List Stmt)
    (hc : (s.threads i).cont = .instr gi :: k) :
    ShLoadAt L i.val (envT Lg M₀ c M T T0 m i) gi (s.threads i).th s.sh := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨ks, δ, p, hG⟩ := hP
  obtain ⟨st, hS, hcont, hr, hb, -, -⟩ := tinv_atT hG i hc
  have hsc : st.cont = .instr gi :: k := by rw [← hcont, hc]
  obtain ⟨hk, hmem, hkdF⟩ := head_info_T hM hT0 hm hT h4 hS hsc
  refine ⟨fun t d a _ _ _ _ hgi _ _ _ _ => (no_ldshT hmem hgi).elim, ?_⟩
  intro t ds a pa q j v v' hgi hpa hq hj hld hwd u hu
  obtain ⟨htw, hlen⟩ := ldv_shapeT hmem hgi
  have hkd0 : kdOf gi.instr = .ldvsh := by rw [hgi]; rfl
  have hkdT : kdF T (ks i) = some .ldvsh := (hkdF .ldvsh).mpr ⟨by rw [hkd0]; rfl, hkd0.symm⟩
  have hk3 := ld_placeT h9 hkdT
  -- the load's site
  have hsrange : 749 ≤ gi.site ∧ gi.site < 757 := by
    have hkey := key_state hM hT0 hm hT h4 hS hsc (by rw [hkd0]; decide)
    rw [hkd0, keyF_tail (by omega)] at hkey
    cases hx : tailK.lookup (ks i - barLast T) with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hE := epiPlOK_ok
      simp only [epiPlOK, Bool.and_eq_true, List.all_eq_true] at hE
      have := hE.2 _ (lookup_mem_tail hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      rw [← hkey.2.1]; exact this
  obtain ⟨hs1, hs2⟩ := hsrange
  -- the load's address
  obtain ⟨r, hie⟩ := iex_someT hM hT0 hm hT h4 hS hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨A, hA, htot, haddrEq⟩ := iex_ldvT hie hgi (guard_noneT hM hT0 hm hT h4 hS hsc)
  obtain ⟨-, -, hAt, hev⟩ := ldv_entryT hA
  obtain ⟨x, hx, hx0⟩ := hev i.val i.isLt
  have hpx : x = (pa : ℤ) := by
    have hu' : (st.regs.toSymRegs.addr a).evalVal (envT Lg M₀ c M T T0 m i) M₀ = some (.int x) := by
      rw [PureRegs.toSymRegs_addr, haddrEq, evalVal_of_isTidOnly (envT_tid Lg M₀ c M T T0 m i) hAt, hx]; rfl
    have hint : isIntOnly (fun v => v == .tid) (st.regs.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr, haddrEq]
      rw [haddrEq] at htot
      exact isIntOnly_tidT hAt (isIntOnly_of_isTotalInt htot)
    have hvar : DefIntSound (envT Lg M₀ c M T T0 m i) (fun v => v == .tid) := by
      intro v hv
      simp only [beq_iff_eq] at hv
      subst hv
      refine ⟨(fun a w h => by cases h), fun u hu => ⟨i.val, ?_⟩⟩
      rw [envT_tid] at hu; exact (Option.some.inj hu).symm
    have := addr_evalVal_eq_of_intOnly hvar hr hb hint hpa hu'
    injection this
  have hpl : ldAT i.val gi.site = pa := by rw [ldAT_of hA hx, hpx]; simp
  have hqp : q = pa := by
    simp only [Launch.placeOf, Launch.sharedCell, hcl, Bool.not_false, if_true, Bool.false_eq_true,
      false_and, if_false, Option.some.injEq] at hq
    exact hq.symm
  subst hqp
  rw [hlen] at hj
  -- the store that wrote the cell
  set li := gi.site - 749 with hli
  have hsl : gi.site = 749 + li := by omega
  obtain ⟨he, hstAe, hA4⟩ := wr_atT (t := i.val) (li := li) (j := j) i.isLt (by omega) hj
  rw [← hsl, hpl] at hstAe hA4
  set e := wrTT.getD (32 * i.val + 4 * li + j) 0 with he_def
  set o : Fin 128 := ⟨e / 16, by omega⟩ with ho
  have hsi : e % 16 < 16 := Nat.mod_lt _ (by omega)
  have hnb : n_bar T = T + 4 := by unfold n_bar; omega
  have hpl8 : p = n_bar T := by
    rcases hG.stand i with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · rw [← hph]; exact ph_lastT h9 (by omega) (hG.le i)
    · rw [hrun] at hbar; cases hbar
  have hko : epiT T + 2 * (e % 16) < ks o := by
    rcases hG.stand o with ⟨hph, -, -⟩ | ⟨hp, -, -⟩
    · by_contra hlt
      have := ph_le_lastT h9 (k := ks o) (by unfold epiT at hlt; omega)
      omega
    · omega
  obtain ⟨a₀, v₀, hA₀, hrd, hnear, -, hval₀⟩ := hG.epi o _ (kdT_st hsi) hko
  obtain ⟨hs711, -, -⟩ := envT_stAddrT Lg M₀ c hT0 hA₀
  have hsite' := stSite_of hM hT0 hm hT h4 hsi hs711
  rw [hsite'] at hA₀ hval₀
  obtain ⟨-, -, hsa⟩ := envT_stAddrT Lg M₀ c hT0 hA₀
  have hbase : a₀ = (q + 4 * j) - (q + 4 * j) % 8 := by rw [← hsa]; exact hstAe
  have hal₀ : a₀ % 8 = 0 := by rw [← hsa]; exact st_alT o.isLt (by omega) (by omega)
  -- the element's item
  rw [envT_ldElT Lg M₀ c i hs1 hs2 hj, ← hli, hpl] at hu
  have ho' : (⟨e / 16 % 128, Nat.mod_lt _ (by omega)⟩ : Fin 128) = o := Fin.ext (by simp only [ho]; omega)
  rw [ho'] at hu
  obtain ⟨w, hwv, hpart⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨hag, hfit⟩ := hval₀ w (by rw [envT_stValT]; exact hwv)
  have hfit32 := partAt_fitsT hfit hpart
  cases hag with
  | refl =>
    have hl := PtxSem.Semantics.MemRead.load_part_cell (m := s.sh.shared) (d := 1) (c := .w64) (w := .w32)
      (k := (q + 4 * j) % 8 / 4) (by decide) (by simpa using hrd)
      (by simpa [Width.bytes] using hal₀) (fun n h0 h8 => by simpa using hnear n h0 (by simpa [Width.bytes] using h8))
      (by omega) hpart
    have hadd : q + j * t.width.bytes = a₀ + (q + 4 * j) % 8 / 4 * Width.w32.bytes := by
      rw [htw]; simp only [Width.bytes]; omega
    have hl' : s.sh.shared.load (a₀ + (q + 4 * j) % 8 / 4 * Width.w32.bytes) .w32 = some u := hl
    rw [hadd, htw, hl', Option.some.injEq] at hld
    subst hld
    have hv' : v' = u := by
      simp only [ITy.widen, htw, if_true, Option.some.injEq] at hwd
      exact hwd.symm
    subst hv'
    exact ⟨.refl _ _, hfit32⟩
  | intPair => simp [Val.partAt] at hpart
end Shl
end Lds

end Sol.TcAnyM.ThreadM
