import Sol.TcAnyM.KeyM
import Sol.TcAnyM.GInvT

/-! # The copies' shared addresses, for T tiles

Each copy writes the shared slot its chunk key (stage, chunk) names: `dstK o key`, the shared address
the recorded copy entry for that slot gives thread `o`. The slots are 16-aligned and pairwise apart.
At the copy's place the run's table entry gives the same address: the prologue's copies are the
recorded entries themselves; a trip's copy at occurrence `p` has the entry of occurrence `p` (below 14)
or the recorded one `3 j` occurrences back (whose shared address the trip shift leaves alone). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-- The loop's copy sites, by chunk. -/
def loopCp : List Nat := [422, 424, 426, 428, 431, 433, 435, 437]
/-- The prologue's copy sites for tiles 0 and 1, by chunk. -/
def preCp0 : List Nat := [175, 177, 179, 181, 183, 185, 187, 189]
def preCp1 : List Nat := [240, 242, 244, 246, 248, 250, 252, 254]

/-- The recorded copy entry standing for stage `st`, chunk `ch`. -/
def cpSite (st ch : Nat) : Nat × Nat :=
  if st = 0 then (preCp0.getD ch 0, 0) else if st = 1 then (preCp1.getD ch 0, 0) else (loopCp.getD ch 0, 0)

/-- A copy entry's shared address for thread `o`. -/
def dEval (o : Nat) (x : Option (SymTerm × SymTerm × Int)) : Option Int := x.bind fun e => evalTidOnly o e.1

/-- The shared slot of chunk key `key` for thread `o`. -/
def dstK (o : Nat) (key : Nat × Nat) : Nat := ((dEval o (TL.cpa.lookup (cpSite key.1 key.2))).getD 0).toNat

/-- The shared address the copy at place `q` writes for thread `o`. -/
def dstT (T : Nat) (o : Fin 128) (q : Nat) : Nat := dstK o.val (keyOfT T q)

/-! ## Checks -/

def preCpOK : Bool := (List.range 16).all fun c => decide (pre_cp.getD c 0 < 846) &&
  preK.lookup (pre_cp.getD c 0) == some (.cpa, (cpSite (c / 8 % 3) (c % 8)).1)

theorem preCpOK_ok : preCpOK = true := by decide +kernel

def tripCpOK : Bool := (List.range 8).all fun ch => decide (trip_cp.getD ch 0 ≤ 29) &&
  tripK.lookup (trip_cp.getD ch 0) == some (.cpa, loopCp.getD ch 0, 0)

theorem tripCpOK_ok : tripCpOK = true := by decide +kernel

/-- The loop sites' recorded entries (occurrences below 14): present, fixed by the trip shift in their
shared address, shaped for it in their source, with the shared address of their stage's slot. -/
def loopCpOK : Bool := (List.range 8).all fun ch => (List.range 14).all fun n =>
  (match TL.cpa.lookup (loopCp.getD ch 0, n) with
    | some e => symTermEq (rn (ρL 768) e.1) e.1 && (shiftS e.2.1).isSome
    | none => false) &&
  (List.range 128).all fun o => dEval o (TL.cpa.lookup (loopCp.getD ch 0, n)) == dEval o (TL.cpa.lookup (cpSite ((n + 2) % 3) ch))

set_option maxRecDepth 100000 in
theorem loopCpOK_ok : loopCpOK = true := by decide +kernel

/-- Every slot's address is present, nonnegative and 16-aligned. -/
def slotOK : Bool := (List.range 128).all fun o => (List.range 24).all fun j =>
  match dEval o (TL.cpa.lookup (cpSite (j / 8) (j % 8))) with
  | some z => decide (0 ≤ z) && z % 16 == 0
  | none => false

set_option maxRecDepth 100000 in
theorem slotOK_ok : slotOK = true := by decide +kernel

/-- Strictly increasing. -/
def chainLt : List Nat → Bool
  | a :: b :: l => decide (a < b) && chainLt (b :: l)
  | _ => true

/-- Merge, by fuel (the kernel reduces it). -/
def merge : Nat → List Nat → List Nat → List Nat
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, a :: l₁, [] => a :: l₁
  | f + 1, a :: l₁, b :: l₂ => if a ≤ b then a :: merge f l₁ (b :: l₂) else b :: merge f (a :: l₁) l₂

/-- Merge sort, by depth. -/
def msort : Nat → List Nat → List Nat
  | 0, l => l
  | d + 1, l => if l.length ≤ 1 then l else
      merge l.length (msort d (l.take (l.length / 2))) (msort d (l.drop (l.length / 2)))

/-- Thread `j / 24`'s slot `j % 24`, in 16-byte units. -/
def slotT : List Nat := (List.range 3072).map fun j => dstK (j / 24) (j % 24 / 8, j % 8) / 16

set_option maxRecDepth 100000 in
theorem slotsT_ok : chainLt (msort 13 slotT) = true := by decide +kernel

theorem merge_perm : ∀ (f : Nat) (l₁ l₂ : List Nat), (merge f l₁ l₂).Perm (l₁ ++ l₂)
  | 0, l₁, l₂ => by simp [merge]
  | _ + 1, [], l₂ => by simp [merge]
  | _ + 1, a :: l₁, [] => by simp [merge]
  | f + 1, a :: l₁, b :: l₂ => by
    simp only [merge]
    split_ifs
    · exact (merge_perm f l₁ (b :: l₂)).cons a
    · have h := (merge_perm f (a :: l₁) l₂).cons b
      refine h.trans ?_
      simpa using (List.perm_middle (a := b) (l₁ := a :: l₁) (l₂ := l₂)).symm

theorem msort_perm : ∀ (d : Nat) (l : List Nat), (msort d l).Perm l
  | 0, l => by simp [msort]
  | d + 1, l => by
    simp only [msort]
    split_ifs
    · exact List.Perm.refl l
    · refine (merge_perm _ _ _).trans ?_
      have h := ((msort_perm d (l.take (l.length / 2))).append (msort_perm d (l.drop (l.length / 2))))
      rw [List.take_append_drop] at h
      exact h

theorem chainLt_pairwise : ∀ l : List Nat, chainLt l = true → l.Pairwise (· < ·)
  | [] , _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := chainLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem slotT_nodup : slotT.Nodup := by
  have h := chainLt_pairwise _ slotsT_ok
  exact ((msort_perm 13 slotT).nodup_iff).mp (h.imp (fun h => Nat.ne_of_lt h))

theorem slotT_inj {j j' : Nat} (hj : j < 3072) (hj' : j' < 3072)
    (h : dstK (j / 24) (j % 24 / 8, j % 8) / 16 = dstK (j' / 24) (j' % 24 / 8, j' % 8) / 16) : j = j' := by
  have hl : slotT.length = 3072 := by simp [slotT]
  exact (List.Nodup.getElem_inj_iff slotT_nodup (i := j) (j := j') (hi := by omega) (hj := by omega)).mp
    (by simp only [slotT, List.getElem_map, List.getElem_range]; exact h)

/-! ## The address facts -/

theorem dstK_al {o : Nat} (ho : o < 128) {key : Nat × Nat} (hst : key.1 < 3) (hch : key.2 < 8) : dstK o key % 16 = 0 := by
  obtain ⟨st, ch⟩ := key
  simp only at hst hch
  have := List.all_eq_true.mp (List.all_eq_true.mp slotOK_ok o (List.mem_range.mpr ho)) (8 * st + ch)
    (List.mem_range.mpr (by omega))
  rw [show (8 * st + ch) / 8 = st by omega, show (8 * st + ch) % 8 = ch by omega] at this
  unfold dstK
  split at this
  · rename_i z hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    simp only [hz, Option.getD_some]
    omega
  · cases this

theorem keyCp_lt (c : Nat) : (keyCp c).1 < 3 ∧ (keyCp c).2 < 8 := by
  unfold keyCp; exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

theorem dst_alT {T : Nat} (h9 : 9 ≤ T) (o : Fin 128) {q : Nat} (hq : IsCp T q) : dstT T o q % 16 = 0 := by
  obtain ⟨c, hc, rfl⟩ := hq
  unfold dstT
  rw [keyOfT_cp h9 hc]
  exact dstK_al o.isLt (keyCp_lt c).1 (keyCp_lt c).2

theorem dst_disjT {T : Nat} (h9 : 9 ≤ T) (o o' : Fin 128) {q q' : Nat} (hq : IsCp T q) (hq' : IsCp T q')
    (hne : ¬ (o' = o ∧ keyOfT T q' = keyOfT T q)) :
    dstT T o q + 16 ≤ dstT T o' q' ∨ dstT T o' q' + 16 ≤ dstT T o q := by
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨c', hc', rfl⟩ := hq'
  unfold dstT
  rw [keyOfT_cp h9 hc, keyOfT_cp h9 hc'] at hne ⊢
  obtain ⟨h1, h2⟩ := keyCp_lt c
  obtain ⟨h1', h2'⟩ := keyCp_lt c'
  have ha := dstK_al o.isLt h1 h2
  have ha' := dstK_al o'.isLt h1' h2'
  have hne' : dstK o.val (keyCp c) / 16 ≠ dstK o'.val (keyCp c') / 16 := by
    intro heq
    have := slotT_inj (j := 24 * o.val + 8 * (keyCp c).1 + (keyCp c).2)
      (j' := 24 * o'.val + 8 * (keyCp c').1 + (keyCp c').2) (by omega) (by omega) (by
        rw [show (24 * o.val + 8 * (keyCp c).1 + (keyCp c).2) / 24 = o.val by omega,
          show (24 * o.val + 8 * (keyCp c).1 + (keyCp c).2) % 24 / 8 = (keyCp c).1 by omega,
          show (24 * o.val + 8 * (keyCp c).1 + (keyCp c).2) % 8 = (keyCp c).2 by omega,
          show (24 * o'.val + 8 * (keyCp c').1 + (keyCp c').2) / 24 = o'.val by omega,
          show (24 * o'.val + 8 * (keyCp c').1 + (keyCp c').2) % 24 / 8 = (keyCp c').1 by omega,
          show (24 * o'.val + 8 * (keyCp c').1 + (keyCp c').2) % 8 = (keyCp c').2 by omega, Prod.mk.eta, Prod.mk.eta]
        exact heq)
    exact hne ⟨Fin.ext (by omega), Prod.ext (by omega) (by omega)⟩
  omega

/-! ## The run's copy entries -/

theorem cpSite_occ (st ch : Nat) : (cpSite st ch).2 = 0 := by unfold cpSite; split_ifs <;> rfl

theorem cpaX_eq (M : Nat) : (TLx M).cpa = genTab TL.cpa cpaSh 14 (loopSites TL.cpa) M := rfl

/-- The slot's recorded entry: present, with the slot's address. -/
theorem slot_entry {o : Nat} (ho : o < 128) {key : Nat × Nat} (h1 : key.1 < 3) (h2 : key.2 < 8) :
    ∃ e, TL.cpa.lookup (cpSite key.1 key.2) = some e ∧ evalTidOnly o e.1 = some (dstK o key : Int) := by
  obtain ⟨st, ch⟩ := key
  simp only at h1 h2
  have := List.all_eq_true.mp (List.all_eq_true.mp slotOK_ok o (List.mem_range.mpr ho)) (8 * st + ch)
    (List.mem_range.mpr (by omega))
  rw [show (8 * st + ch) / 8 = st by omega, show (8 * st + ch) % 8 = ch by omega] at this
  unfold dstK dEval at *
  cases he : TL.cpa.lookup (cpSite st ch) with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.bind_some] at this ⊢
    split at this
    · rename_i z hz
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      refine ⟨e, rfl, ?_⟩
      rw [hz]; simp only [Option.getD_some, Option.some.injEq]; omega
    · cases this

theorem evalTidOnly_rn {D : SymTerm} (h : rn (ρL 768) D = D) (d o : Nat) :
    evalTidOnly o (rn (ρL d) D) = evalTidOnly o D := by rw [rn_fix_any h d]

/-- Copy `c` of the T-tile run: its key, its entry in the run's table, and the entry's shared address,
thread by thread, its slot's. -/
theorem cp_entry {M T c : Nat} (hM : Mroom M) (h9 : 9 ≤ T) (h4 : T ≤ 1000) (hc : c < n_cp T) :
    ∃ s n D S z, keyF T (pos_cp c) = some (.cpa, s, some n) ∧ (TLx M).cpa.lookup (s, n) = some (D, S, z) ∧
      ∀ o, o < 128 → evalTidOnly o D = some (dstK o (keyCp c) : Int) := by
  have hk1 := (keyCp_lt c).1
  have hk2 := (keyCp_lt c).2
  by_cases hc16 : c < 16
  · have hp := List.all_eq_true.mp preCpOK_ok c (List.mem_range.mpr hc16)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have hpos : pos_cp c = pre_cp.getD c 0 := by unfold pos_cp; simp [hc16]
    obtain ⟨e, he, -⟩ := slot_entry (o := 0) (by omega) hk1 hk2
    obtain ⟨D, S, z⟩ := e
    refine ⟨(cpSite (keyCp c).1 (keyCp c).2).1, 0, D, S, z, ?_, ?_, fun o ho => ?_⟩
    · rw [hpos, keyF_lt hp.1, hp.2]; rfl
    · rw [cpaX_eq, lookup_genTab_lo' (by omega)]
      have := cpSite_occ (keyCp c).1 (keyCp c).2
      rw [← this, Prod.mk.eta]; exact he
    · obtain ⟨e', he', hev⟩ := slot_entry ho hk1 hk2
      rw [he] at he'; cases he'; exact hev
  · have hT8 : n_cp T = 8 * T := rfl
    set p := (c - 16) / 8 with hpdef
    set ch := (c - 16) % 8 with hchdef
    have hch : ch < 8 := Nat.mod_lt _ (by omega)
    have ht := List.all_eq_true.mp tripCpOK_ok ch (List.mem_range.mpr hch)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    have hpos : pos_cp c = 846 + 578 * p + trip_cp.getD ch 0 := by unfold pos_cp; simp only [hc16, ite_false, hpdef, hchdef]
    have hkey : keyCp c = ((p + 2) % 3, ch) := by
      unfold keyCp; ext <;> simp only <;> omega
    have hkF : keyF T (pos_cp c) = some (.cpa, loopCp.getD ch 0, some p) := by
      rw [hpos, keyF_trip (by omega) (by unfold barLast; omega),
        show (846 + 578 * p + trip_cp.getD ch 0 - 846) % 578 = trip_cp.getD ch 0 by omega,
        show (846 + 578 * p + trip_cp.getD ch 0 - 846) / 578 = p by omega, ht.2]
      simp
    have hl := List.all_eq_true.mp loopCpOK_ok ch (List.mem_range.mpr hch)
    rw [hkey]
    by_cases hp14 : p < 14
    · have hn := List.all_eq_true.mp hl p (List.mem_range.mpr hp14)
      simp only [Bool.and_eq_true] at hn
      obtain ⟨hn1, hn2⟩ := hn
      cases he : TL.cpa.lookup (loopCp.getD ch 0, p) with
      | none => rw [he] at hn1; cases hn1
      | some e =>
        obtain ⟨D, S, z⟩ := e
        refine ⟨loopCp.getD ch 0, p, D, S, z, hkF, by rw [cpaX_eq, lookup_genTab_lo' hp14]; exact he,
          fun o ho => ?_⟩
        have hev := List.all_eq_true.mp hn2 o (List.mem_range.mpr ho)
        simp only [beq_iff_eq, he, dEval, Option.bind_some] at hev
        obtain ⟨e', he', hev'⟩ := slot_entry ho (key := ((p + 2) % 3, ch)) (Nat.mod_lt _ (by omega)) hch
        simp only at he'
        rw [he'] at hev; simp only [Option.bind_some] at hev
        rw [hev, hev']
    · set n0 := 11 + (p - 11) % 3 with hn0
      set j := (p - n0) / 3 with hj
      have hpj : n0 + 3 * j = p := by omega
      have hn := List.all_eq_true.mp hl n0 (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at hn
      obtain ⟨hn1, hn2⟩ := hn
      cases he : TL.cpa.lookup (loopCp.getD ch 0, n0) with
      | none => rw [he] at hn1; cases hn1
      | some e =>
        obtain ⟨D0, S0, z⟩ := e
        rw [he] at hn1
        simp only [Bool.and_eq_true] at hn1
        obtain ⟨hfix, hsh⟩ := hn1
        have hfix' : rn (ρL 768) D0 = D0 := (symTermEq_iff _ _).mp hfix
        have hb : (TLx M).cpa.lookup (loopCp.getD ch 0, n0) = some (D0, S0, z) := by
          rw [cpaX_eq, lookup_genTab_lo' (by omega)]; exact he
        unfold Mroom Mmax at hM
        obtain ⟨S', -, hS'⟩ := cpaX_perAll j (show 1 ≤ n0 by omega) (by omega) hb hsh
        rw [hpj] at hS'
        refine ⟨loopCp.getD ch 0, p, _, S', z, hkF, hS', fun o ho => ?_⟩
        rw [evalTidOnly_rn hfix']
        have hev := List.all_eq_true.mp hn2 o (List.mem_range.mpr ho)
        simp only [beq_iff_eq, he, dEval, Option.bind_some] at hev
        obtain ⟨e', he', hev'⟩ := slot_entry ho (key := ((p + 2) % 3, ch)) (Nat.mod_lt _ (by omega)) hch
        simp only at he'
        rw [show (n0 + 2) % 3 = (p + 2) % 3 by omega, he'] at hev
        simp only [Option.bind_some] at hev
        rw [hev, hev']

end Sol.TcAnyM.ThreadM
