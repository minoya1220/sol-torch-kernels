import Sol.TcK192.GemmCpaG

/-! # The epilogue's addresses

Each epilogue store's and load's shared address, by thread and site, as the checker recorded them;
the stores 8-aligned and 8 bytes apart; and for each load element the store whose cell it reads
(`wrT`), all checked by the kernel. -/

namespace Sol.TcK192.GemmEpiTabG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG Sol.TcK192.GemmInvG Sol.TcK192.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-- Thread `t`'s store address at site `s`. -/
def stA (t s : Nat) : Nat := match stwL.lookup s with | some (A, _) => ((evalTidOnly t A).getD 0).toNat | none => 0

/-- Thread `t`'s load address at site `s`. -/
def ldA (t s : Nat) : Nat := match ldvL.lookup s with | some A => ((evalTidOnly t A).getD 0).toNat | none => 0

-- The writer of each load element, `16 * thread + store`, at `(32 * t + 4 * load + j)`.
set_option maxRecDepth 100000 in
#lit wrT : List Nat :=
  let m : Std.HashMap Nat Nat := (List.range 2048).foldl (fun m e => m.insert (stA (e / 16) (711 + e % 16)) e) {}
  (List.range 4096).map fun x =>
    let A := ldA (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
    (m.get? (A - A % 8)).getD 0


/-- The recorded stores: sites 711 to 726, tid-only addresses with values for every thread. -/
def stwLOK : Bool := stwL.map (·.1) == List.range' 711 16 &&
  stwL.all fun (_, A, _) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

/-- The recorded loads: sites 749 to 756, tid-only addresses with values for every thread. -/
def ldvLOK : Bool := ldvL.map (·.1) == List.range' 749 8 &&
  ldvL.all fun (_, A) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

set_option maxRecDepth 100000 in
theorem stwLOK_ok : stwLOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ldvLOK_ok : ldvLOK = true := by decide +kernel

/-- The stores' 8-byte slots, by `16 * thread + store`. -/
def stSlotL : List Nat := (List.range 2048).map fun e => stA (e / 16) (711 + e % 16) / 8

def stAlOK : Bool := (List.range 2048).all fun e => stA (e / 16) (711 + e % 16) % 8 == 0

def stSlotsOK : Bool := chainLt (msort 12 stSlotL)

set_option maxRecDepth 100000 in
theorem stAlOK_ok : stAlOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stSlotsOK_ok : stSlotsOK = true := by decide +kernel

/-- Load element `x` reads the cell of store `e`: the 8-byte block holding it. -/
def wrAt (x e : Nat) : Bool :=
  let A := ldA (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
  decide (e < 2048) && stA (e / 16) (711 + e % 16) == A - A % 8 && A % 4 == 0

/-- Each load element from `x` on in `l` checks. -/
def wrChk : Nat → List Nat → Bool
  | _, [] => true
  | x, e :: l => wrAt x e && wrChk (x + 1) l

/-- The writers of load elements `512 * n` to `512 * n + 511`. -/
def wrOK (n : Nat) : Bool := wrChk (512 * n) ((wrT.drop (512 * n)).take 512)

def wrLen : Bool := wrT.length == 4096
theorem wrLen_ok : wrLen = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_0 : wrOK 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_1 : wrOK 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_2 : wrOK 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_3 : wrOK 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_4 : wrOK 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_5 : wrOK 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_6 : wrOK 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wrOK_7 : wrOK 7 = true := by decide +kernel

/-- The stores' places: 2462, 2464, ..., 2492, at sites 711 to 726. -/
def stPlOK : Bool := (List.range 16).all fun si => kdAt (2462 + 2 * si) == .stsh && stSite (2462 + 2 * si) == 711 + si

theorem stPlOK_ok : stPlOK = true := by decide +kernel

/-- The loads' places: after the last barrier, at sites 749 to 756. -/
def ldPlOK : Bool := (List.range 2698).all fun k => kdAt k != .ldvsh || (decide (2495 ≤ k) &&
  decide (749 ≤ stSite k) && decide (stSite k < 757))

theorem ldPlOK_ok : ldPlOK = true := by decide +kernel

/-! ## From the checks -/



theorem stw_entry {s : Nat} {A V : SymTerm} (h : stwL.lookup s = some (A, V)) :
    711 ≤ s ∧ s < 727 ∧ isTidOnlyIntTerm A = true ∧ ∀ t < 128, ∃ x, evalTidOnly t A = some x ∧ 0 ≤ x := by
  have hm := lookup_mem h
  have hok := stwLOK_ok
  simp only [stwLOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hsites, hall⟩ := hok
  have hs : s ∈ stwL.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [hsites, List.mem_range'] at hs
  have := hall _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  refine ⟨by omega, by omega, this.1, fun t ht => ?_⟩
  have h2 := this.2 t ht
  split at h2
  · exact ⟨_, by assumption, of_decide_eq_true h2⟩
  · cases h2

theorem ldv_entry {s : Nat} {A : SymTerm} (h : ldvL.lookup s = some A) :
    749 ≤ s ∧ s < 757 ∧ isTidOnlyIntTerm A = true ∧ ∀ t < 128, ∃ x, evalTidOnly t A = some x ∧ 0 ≤ x := by
  have hm := lookup_mem h
  have hok := ldvLOK_ok
  simp only [ldvLOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hsites, hall⟩ := hok
  have hs : s ∈ ldvL.map (·.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [hsites, List.mem_range'] at hs
  have := hall _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  refine ⟨by omega, by omega, this.1, fun t ht => ?_⟩
  have h2 := this.2 t ht
  split at h2
  · exact ⟨_, by assumption, of_decide_eq_true h2⟩
  · cases h2

theorem stA_of {t s : Nat} {A V : SymTerm} {x : Int} (h : stwL.lookup s = some (A, V))
    (he : evalTidOnly t A = some x) : stA t s = x.toNat := by
  simp [stA, h, he]

theorem ldA_of {t s : Nat} {A : SymTerm} {x : Int} (h : ldvL.lookup s = some A)
    (he : evalTidOnly t A = some x) : ldA t s = x.toNat := by
  simp [ldA, h, he]

theorem st_al {t s : Nat} (ht : t < 128) (h1 : 711 ≤ s) (h2 : s < 727) : stA t s % 8 = 0 := by
  have := List.all_eq_true.mp stAlOK_ok (16 * t + (s - 711)) (List.mem_range.mpr (by omega))
  rw [show (16 * t + (s - 711)) / 16 = t by omega, show 711 + (16 * t + (s - 711)) % 16 = s by omega] at this
  simpa using this

theorem stSlotL_nodup : stSlotL.Nodup := by
  have h := chainLt_pairwise _ stSlotsOK_ok
  exact ((msort_perm 12 stSlotL).nodup_iff).mp (h.imp (fun h => Nat.ne_of_lt h))

/-- Two stores of the epilogue, by different threads or at different sites, are 8 bytes apart. -/
theorem st_apart {t t' s s' : Nat} (ht : t < 128) (ht' : t' < 128) (h1 : 711 ≤ s) (h2 : s < 727)
    (h1' : 711 ≤ s') (h2' : s' < 727) (hne : ¬ (t = t' ∧ s = s')) :
    stA t s + 8 ≤ stA t' s' ∨ stA t' s' + 8 ≤ stA t s := by
  have hl : stSlotL.length = 2048 := by simp [stSlotL]
  have hinj := (List.Nodup.getElem_inj_iff stSlotL_nodup (i := 16 * t + (s - 711)) (j := 16 * t' + (s' - 711))
    (hi := by omega) (hj := by omega))
  simp only [stSlotL, List.getElem_map, List.getElem_range] at hinj
  rw [show (16 * t + (s - 711)) / 16 = t by omega, show 711 + (16 * t + (s - 711)) % 16 = s by omega,
    show (16 * t' + (s' - 711)) / 16 = t' by omega, show 711 + (16 * t' + (s' - 711)) % 16 = s' by omega] at hinj
  have hd : stA t s / 8 ≠ stA t' s' / 8 := fun he => hne (by have := hinj.mp he; omega)
  have a1 := st_al ht h1 h2
  have a2 := st_al ht' h1' h2'
  omega

theorem wrChk_at : ∀ (x : Nat) (l : List Nat), wrChk x l = true → ∀ k (hk : k < l.length), wrAt (x + k) l[k] = true
  | _, [], _, k, hk => by simp at hk
  | x, e :: l, h, k, hk => by
    simp only [wrChk, Bool.and_eq_true] at h
    rcases k with _ | k
    · simpa using h.1
    · have := wrChk_at (x + 1) l h.2 k (by simpa using hk)
      rw [show x + (k + 1) = x + 1 + k by omega]; simpa using this

theorem wr_ok (n : Nat) (hn : n < 8) : wrOK n = true := by
  interval_cases n
  exacts [wrOK_0, wrOK_1, wrOK_2, wrOK_3, wrOK_4, wrOK_5, wrOK_6, wrOK_7]

/-- The store whose cell load element `j` of load `li` of thread `t` reads: `wrT`'s entry. -/
theorem wr_at {t li j : Nat} (ht : t < 128) (hl : li < 8) (hj : j < 4) :
    wrT.getD (32 * t + 4 * li + j) 0 < 2048 ∧
      stA (wrT.getD (32 * t + 4 * li + j) 0 / 16) (711 + wrT.getD (32 * t + 4 * li + j) 0 % 16) =
        (ldA t (749 + li) + 4 * j) - (ldA t (749 + li) + 4 * j) % 8 ∧
      (ldA t (749 + li) + 4 * j) % 4 = 0 := by
  set x := 32 * t + 4 * li + j with hx
  have hlen : wrT.length = 4096 := by simpa [wrLen] using wrLen_ok
  have hc := wrChk_at _ _ (wr_ok (x / 512) (by omega)) (x % 512) (by simp; omega)
  have hidx : 512 * (x / 512) + x % 512 = x := by omega
  rw [hidx] at hc
  have hget : ((wrT.drop (512 * (x / 512))).take 512)[x % 512]'(by simp; omega) = wrT.getD x 0 := by
    simp only [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
  rw [hget] at hc
  simp only [wrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rw [show x / 32 = t by omega, show 749 + x / 4 % 8 = 749 + li by omega, show x % 4 = j by omega] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- An epilogue store place: at sites 711 to 726, place `2462 + 2 * (site - 711)`. -/
theorem st_place {q : Nat} (hq : q < 2698) (h : kdAt q = .stsh) :
    711 ≤ stSite q ∧ stSite q < 727 ∧ q = 2462 + 2 * (stSite q - 711) := by
  have hp := List.all_eq_true.mp placesOK_ok q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have h5 := hp.1.2
  simp only [h, decide_true] at h5
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h5.symm
  simp only [epiStart] at h1
  have := List.all_eq_true.mp stPlOK_ok ((q - 2462) / 2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [show 2462 + 2 * ((q - 2462) / 2) = q by omega] at this
  omega

theorem st_place_of {si : Nat} (h : si < 16) : kdAt (2462 + 2 * si) = .stsh ∧ stSite (2462 + 2 * si) = 711 + si := by
  have := List.all_eq_true.mp stPlOK_ok si (List.mem_range.mpr h)
  simpa using this

theorem ld_place {k : Nat} (hk : k < 2698) (h : kdAt k = .ldvsh) :
    2495 ≤ k ∧ 749 ≤ stSite k ∧ stSite k < 757 := by
  have := List.all_eq_true.mp ldPlOK_ok k (List.mem_range.mpr hk)
  simp only [h, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

end Sol.TcK192.GemmEpiTabG
