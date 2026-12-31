import Sol.TcK512.GemmLdmDataG
import PtxSem.Semantics.MemoryCells

/-! # The epilogue's shared exchange

The valuation's epilogue items against the stores and loads: the stores' addresses are 8-aligned and
8 bytes apart (`hstA_ok`, `hstD_ok`), and each load element reads, from the cell the invariant keeps
for the store `wrT` names, the half of the stored pair the valuation gives it (`shl_data`). -/

namespace Sol.TcK512.GemmEnvG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
  Sol.TcK512.GemmInvG Sol.TcK512.GemmAddrG Sol.TcK512.GemmEpiTabG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StepVal
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## Checks -/

/-- No scalar `ld.shared`; every vector `ld.shared` loads four 32-bit elements. -/
def ldsOK : Bool := (flat body).all fun g => match g.instr with
  | .ld .shared .. => false
  | .ldv .shared t _ ds _ => decide (t.width = .w32) && ds.length == 4
  | _ => true

theorem ldsOK_ok : ldsOK = true := by decide +kernel

/-- Phase 8 is from place 5385 on. -/
def ph8OK : Bool := (List.range 5589).all fun k => (ph k == 12) == decide (5385 ≤ k)

theorem ph8OK_ok : ph8OK = true := by decide +kernel

theorem ph8 {k : Nat} (hk : k ≤ 5588) : ph k = 12 ↔ 5385 ≤ k := by
  have := List.all_eq_true.mp ph8OK_ok k (List.mem_range.mpr (by omega))
  by_cases h1 : ph k = 12 <;> by_cases h2 : 5385 ≤ k <;> simp_all

theorem no_ldsh {g : GInstr} (hm : g ∈ flat body) {t : ITy} {d : Reg B32} {a : Address Space.shared.addrTy}
    (hg : g.instr = .ld .shared t .w32 d a) : False := by
  have := List.all_eq_true.mp ldsOK_ok g hm
  rw [hg] at this; simp at this

theorem ldv_shape {g : GInstr} (hm : g ∈ flat body) {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} (hg : g.instr = .ldv .shared t .w32 ds a) : t.width = .w32 ∧ ds.length = 4 := by
  have := List.all_eq_true.mp ldsOK_ok g hm
  rw [hg] at this; simpa using this

/-! ## Terms -/

/-- A tid-only term that is integer-only for some variables is for `tid` alone. -/
theorem isIntOnly_tid {d : Var → Bool} : ∀ {t : SymTerm}, isTidOnlyIntTerm t = true → isIntOnly d t = true →
    isIntOnly (fun v => v == .tid) t = true
  | .const _, _, _ => rfl
  | .unknown, h, _ => by simp [isTidOnlyIntTerm] at h
  | .var v, h, _ => by cases v <;> simp_all [isTidOnlyIntTerm, isIntOnly]
  | .app1 f a, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨hi.1, isIntOnly_tid h.2 hi.2⟩
  | .app2 f a b, h, hi => by
    simp only [isTidOnlyIntTerm, isIntOnly, Bool.and_eq_true] at h hi ⊢
    exact ⟨⟨hi.1.1, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
  | .app3 f a b c, h, hi => by
    simp only [isIntOnly, Bool.and_eq_true] at hi ⊢
    cases f <;> simp only [isTidOnlyIntTerm, Bool.and_eq_true] at h <;>
      first
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tid h.1.1 hi.1.1.2⟩, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
      | exact ⟨⟨⟨hi.1.1.1, isIntOnly_tid h.1.1.2 hi.1.1.2⟩, isIntOnly_tid h.1.2 hi.1.2⟩, isIntOnly_tid h.2 hi.2⟩
      | simp at h

theorem iex_ldv {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} (hie : iex pr gi = some r) (hgi : gi.instr = .ldv .shared t .w32 ds a)
    (hg : gi.guard = none) :
    ∃ A, ldvL.lookup gi.site = some A ∧ isTotalInt (paramSpecIntVar ps) (pr.addr a) = true ∧ pr.addr a = A := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = true := by simp [isShvI, hg, hgi]
  have hie' : pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi) = some r := hie
  simp only [pathExecT, h1, h2, Bool.false_eq_true, ↓reduceIte] at hie'
  rw [shvCase.eq_def] at hie'
  simp only [hg, hgi] at hie'
  rcases hA : TL.ldv.lookup gi.site with _ | A
  · rw [hA] at hie'; cases hie'
  · rw [hA] at hie'
    simp only [bind, Option.bind] at hie'
    split_ifs at hie' with hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨A, hA, hc.1, (symTermEq_iff _ _).mp hc.2⟩

/-! ## The epilogue items' values -/

section Items
variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

theorem envV_stAddr {o : Fin 128} {s a : Nat} (h : envV L M₀ c o (.warpValue s 3 1) = some (.int a)) :
    711 ≤ s ∧ s < 727 ∧ stA o.val s = a := by
  rw [envV_epi L M₀ c o s 3 1 (by omega)] at h
  simp only [epiV, and_self, if_true] at h
  rcases hl : stwL.lookup s with _ | ⟨A, V⟩
  · rw [hl] at h; cases h
  rw [hl] at h
  simp only [Option.bind_some] at h
  rcases he : evalTidOnly o.val A with _ | x
  · rw [he] at h; cases h
  rw [he] at h
  simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at h
  obtain ⟨h1, h2, -⟩ := stw_entry hl
  refine ⟨h1, h2, ?_⟩
  rw [stA_of hl he, h]; simp

theorem envV_stVal (o : Fin 128) (s : Nat) : envV L M₀ c o (.warpValue s 3 0) = stwV L M₀ c o s := by
  rw [envV_epi L M₀ c o s 3 0 (by omega)]
  simp [epiV]

theorem envV_ldEl (i : Fin 128) {s j : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (hj : j < 4) :
    envV L M₀ c i (.warpValue s 2 (2 + j)) =
      (stwV L M₀ c ⟨wrT.getD (32 * i.val + 4 * (s - 749) + j) 0 / 16 % 128, Nat.mod_lt _ (by omega)⟩
        (711 + wrT.getD (32 * i.val + 4 * (s - 749) + j) 0 % 16)).bind
        (Val.partAt 1 ((ldA i.val s + 4 * j) % 8 / 4)) := by
  rw [envV_epi L M₀ c i s 2 (2 + j) (by omega)]
  simp only [epiV, true_and]
  rw [if_neg (show ¬ (2 + j = 1) by omega),
    if_pos (show 2 ≤ 2 + j ∧ 2 + j < 6 ∧ 749 ≤ s ∧ s < 757 by omega)]
  simp only [show 2 + j - 2 = j by omega]
  rw [if_neg (show ¬ ((2 : Nat) = 3 ∧ 2 + j = 1) by omega), if_neg (show ¬ ((2 : Nat) = 3 ∧ 2 + j = 0) by omega)]

/-- The valuation's store addresses are 8-aligned. -/
theorem hstA_ok (o : Fin 128) (q a : Nat) (_hq : q < 5588) (_hk : kdAt q = .stsh)
    (h : envV L M₀ c o (.warpValue (stSite q) 3 1) = some (.int a)) : a % 8 = 0 := by
  obtain ⟨h1, h2, h3⟩ := envV_stAddr L M₀ c h
  rw [← h3]; exact st_al o.isLt h1 h2

/-- The valuation's store addresses of two different stores are 8 bytes apart. -/
theorem hstD_ok (o o' : Fin 128) (q q' a a' : Nat) (hq : q < 5588) (hq' : q' < 5588) (hk : kdAt q = .stsh)
    (hk' : kdAt q' = .stsh) (hne : o = o' → q ≠ q')
    (h : envV L M₀ c o (.warpValue (stSite q) 3 1) = some (.int a))
    (h' : envV L M₀ c o' (.warpValue (stSite q') 3 1) = some (.int a')) : a + 8 ≤ a' ∨ a' + 8 ≤ a := by
  obtain ⟨h1, h2, h3⟩ := envV_stAddr L M₀ c h
  obtain ⟨h1', h2', h3'⟩ := envV_stAddr L M₀ c h'
  obtain ⟨-, -, hpq⟩ := st_place hq hk
  obtain ⟨-, -, hpq'⟩ := st_place hq' hk'
  rw [← h3, ← h3']
  refine st_apart o.isLt o'.isLt h1 h2 h1' h2' ?_
  rintro ⟨ho, hs⟩
  exact hne (Fin.ext ho) (by omega)

end Items

/-! ## The loads -/

section Shl
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}

theorem partAt_fits {w u : Val 𝕜} {h : Nat} (hf : w.IntFits .w64) (hp : w.partAt 1 h = some u) : u.IntFits .w32 := by
  cases w with
  | pair lo hi =>
    obtain ⟨hh, hhalf, hlo, hhi⟩ := hf
    simp only [Width.half?, Option.some.injEq] at hhalf
    subst hhalf
    simp only [Val.partAt] at hp
    split_ifs at hp with h1 h2 h3 <;> simp_all
  | int _ => simp [Val.partAt] at hp
  | num _ _ => simp [Val.partAt] at hp

/-- The epilogue's shared loads (`hshl`): each load element reads the half of the stored pair the
valuation gives it. -/
theorem shl_data (hcl : L.clustered = false) (s : SCTAConfig 𝕜 128) (i : Fin 128)
    (hP : PInv L (envV Lg M₀ c) M₀ W_all src dst s.threads s.sh.toCTALocal)
    (hrun : (s.threads i).th.status = .running) (gi : GInstr) (k : List Stmt)
    (hc : (s.threads i).cont = .instr gi :: k) :
    ShLoadAt L i.val (envV Lg M₀ c i) gi (s.threads i).th s.sh := by
  obtain ⟨ks, δ, p, hG⟩ := hP
  obtain ⟨st, hS, hcont, hr, hb, -, -⟩ := tinv_at hG i hc
  have hsc : st.cont = .instr gi :: k := by rw [← hcont, hc]
  obtain ⟨hk, htab, hmem, hkd⟩ := head_info hS hsc
  refine ⟨fun t d a _ _ _ _ hgi _ _ _ _ => (no_ldsh hmem hgi).elim, ?_⟩
  intro t ds a pa q j v v' hgi hpa hq hj hld hwd u hu
  obtain ⟨htw, hlen⟩ := ldv_shape hmem hgi
  have hkd' : kdAt (ks i) = .ldvsh := by rw [hkd, hgi]; rfl
  obtain ⟨hk3, hs1, hs2⟩ := ld_place hk hkd'
  have hsite : stSite (ks i) = gi.site := by simp [stSite, htab]
  rw [hsite] at hs1 hs2
  -- the load's address
  obtain ⟨r, hie⟩ := iex_some hS hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨A, hA, htot, haddrEq⟩ := iex_ldv hie hgi (guard_none hS hsc)
  obtain ⟨-, -, hAt, hev⟩ := ldv_entry hA
  obtain ⟨x, hx, hx0⟩ := hev i.val i.isLt
  have hpx : x = (pa : ℤ) := by
    have hu' : (st.regs.toSymRegs.addr a).evalVal (envV Lg M₀ c i) M₀ = some (.int x) := by
      rw [PureRegs.toSymRegs_addr, haddrEq, evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hAt, hx]; rfl
    have hint : isIntOnly (fun v => v == .tid) (st.regs.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr, haddrEq]
      rw [haddrEq] at htot
      exact isIntOnly_tid hAt (isIntOnly_of_isTotalInt htot)
    have hvar : DefIntSound (envV Lg M₀ c i) (fun v => v == .tid) := by
      intro v hv
      simp only [beq_iff_eq] at hv
      subst hv
      refine ⟨(fun a w h => by cases h), fun u hu => ⟨i.val, ?_⟩⟩
      rw [envV_tid] at hu; exact (Option.some.inj hu).symm
    have := addr_evalVal_eq_of_intOnly hvar hr hb hint hpa hu'
    injection this
  have hpl : ldA i.val gi.site = pa := by rw [ldA_of hA hx, hpx]; simp
  have hqp : q = pa := by
    simp only [Launch.placeOf, Launch.sharedCell, hcl, Bool.not_false, if_true, Bool.false_eq_true,
      false_and, if_false, Option.some.injEq] at hq
    exact hq.symm
  subst hqp
  rw [hlen] at hj
  -- the store that wrote the cell
  set li := gi.site - 749 with hli
  have hsl : gi.site = 749 + li := by omega
  obtain ⟨he, hstAe, hA4⟩ := wr_at (t := i.val) (li := li) (j := j) i.isLt (by omega) hj
  rw [← hsl, hpl] at hstAe hA4
  set e := wrT.getD (32 * i.val + 4 * li + j) 0 with he_def
  set o : Fin 128 := ⟨e / 16, by omega⟩ with ho
  obtain ⟨hsq, hsite'⟩ := st_place_of (si := e % 16) (Nat.mod_lt _ (by omega))
  have hle := fun j => hG.le j
  simp only [endPos] at hle
  have hp8 : p = 12 := by
    rcases hG.stand i with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · rw [← hph]; exact (ph8 (hle i)).mpr hk3
    · rw [hrun] at hbar; cases hbar
  have hko : 5352 + 2 * (e % 16) < ks o := by
    rcases hG.stand o with ⟨hph, -, -⟩ | ⟨hp, -, -⟩
    · have := (ph8 (hle o)).mp (by rw [hph, hp8]); omega
    · omega
  obtain ⟨a₀, v₀, hA₀, hrd, hnear, -, hval₀⟩ := hG.epi o _ hsq hko
  rw [hsite'] at hA₀ hval₀
  obtain ⟨-, -, hsa⟩ := envV_stAddr Lg M₀ c hA₀
  have hbase : a₀ = (q + 4 * j) - (q + 4 * j) % 8 := by rw [← hsa]; exact hstAe
  have hal₀ : a₀ % 8 = 0 := by rw [← hsa]; exact st_al o.isLt (by omega) (by omega)
  -- the element's item
  rw [envV_ldEl Lg M₀ c i hs1 hs2 hj, ← hli, hpl] at hu
  have ho' : (⟨e / 16 % 128, Nat.mod_lt _ (by omega)⟩ : Fin 128) = o := Fin.ext (by simp only [ho]; omega)
  rw [ho'] at hu
  obtain ⟨w, hwv, hpart⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨hag, hfit⟩ := hval₀ w (by rw [envV_stVal]; exact hwv)
  have hfit32 := partAt_fits hfit hpart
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

end Sol.TcK512.GemmEnvG
