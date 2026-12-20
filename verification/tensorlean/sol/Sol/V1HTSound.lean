import Sol.V1HTPaths
import Sol.V1HTEval
import Sol.V1HSound
import Sol.F32TSound
import Sol.AddSymSound

/-! # Per-thread soundness for the vector-width-1 16-bit three-input kernel, symbolic shapes

Each thread with a row (`t < T`) and an element in it (`r < n`) reads the three inputs' elements at
`A + 2 r`, `B + 2 r` and `C + 2 r` and writes one 16-bit element at `P + 2 r`. A thread's shape
`S : Sh3` gives the 16-bit two-input shapes `S.abH` and `S.acH`, so the two-input lemmas apply. In Lean the
third input's pointer and stride are `e` and `se`, which keeps `c` for the CTA index. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.V1HT
open N IntEval
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT qW cell16 envI)
open Sol.F32 (mkDec mkDec_sound checkRun of_checkRun t_eq)
open Sol.F32T (Sh3 Sh3.abH Sh3.acH Sh3.CH envIT paramSum)
open Sol.V1H (PreW rFacts)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {bd : Stmt} {u : SymTerm → SymTerm → SymTerm → SymTerm}

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. Only the output must be
aligned, to its 4-byte elements. -/
structure V1HTLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  pe : MemRead.load L.param 16 .w64 = some (.int e)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p6 : MemRead.load L.param 44 .w32 = some (.int p44)
  psa : MemRead.load L.param 48 .w32 = some (.int sa)
  psb : MemRead.load L.param 52 .w32 = some (.int sb)
  pse : MemRead.load L.param 56 .w32 = some (.int se)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p440 : 0 ≤ p44
  p441 : p44 < 2 ^ 32
  sa0 : 0 ≤ sa
  sb0 : 0 ≤ sb
  se0 : 0 ≤ se
  so0 : 0 ≤ so
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  se1 : se < 2 ^ 31
  so1 : so < 2 ^ 31
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  o2 : o % 2 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * W + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * W + 64 < 2 ^ 62
  eEnd : e + 2 * ((T / W) * se) + 2 * W + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 2 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ b
  sepE : e + 2 * ((T / W) * se) + 2 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 2 * W + 8 ≤ e

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

def shape (a b e o n W T sa sb se so : ℤ) (c i : ℕ) : Sh3 := ⟨c, i, a, b, e, o, n, W, T, sa, sb, se, so⟩

theorem cta_lt (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envIT_sound (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envIT (shape a b e o n W T sa sb se so c i) v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
  have hc := cta_lt hL c
  intro v z h
  unfold envIT at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shape] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pa | exact hL.pb | exact hL.pe | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.psa | exact hL.psb | exact hL.pse | exact hL.pso)

theorem preT (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (shape a b e o n W T sa sb se so c i).abH := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shape, Sh3.abH], by simp [shape, Sh3.abH]; omega, by simp [shape, Sh3.abH], ?_, hL.T0, hL.T1,
    hL.W1, hL.W2⟩
  simp only [Sh.t, shape, Sh3.abH]; omega

/-- The thread facts hold for both views of a shape. -/
theorem preT_toAc {S : Sh3} (h : PreT S.abH) : PreT S.acH := ⟨h.tid0, h.tid1, h.cx0, h.t1, h.T0, h.T1, h.W1, h.W2⟩

/-- What a thread with work needs, for both two-input views of its shape. -/
def PreW3 (S : Sh3) : Prop := PreW S.abH ∧ PreW S.acH

theorem preW (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape a b e o n W T sa sb se so c i).abH.t < T) : PreW3 (shape a b e o n W T sa sb se so c i) := by
  have hT := preT hL c i
  set s := (shape a b e o n W T sa sb se so c i).abH with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have ma := Int.mul_le_mul_of_nonneg_right hqle hL.sa0
  have mb := Int.mul_le_mul_of_nonneg_right hqle hL.sb0
  have me := Int.mul_le_mul_of_nonneg_right hqle hL.se0
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qa; have := hL.qb; have := hL.qe; have := hL.qo; have := hL.aEnd; have := hL.bEnd
  have := hL.eEnd; have := hL.oEnd
  refine ⟨⟨hT, ht, hL.n0, hL.n1, hL.sa0, hL.sb0, hL.so0, hL.sa1, hL.sb1, hL.so1, hL.a0, hL.b0, hL.o0,
    (by show s.q * sa < 2 ^ 31; omega), (by show s.q * sb < 2 ^ 31; omega),
    (by show s.q * so < 2 ^ 31; omega),
    (by show a + 2 * (s.q * sa) + 2 * W + 64 < 2 ^ 62; omega),
    (by show b + 2 * (s.q * sb) + 2 * W + 64 < 2 ^ 62; omega),
    (by show o + 2 * (s.q * so) + 2 * W + 64 < 2 ^ 62; omega)⟩,
    ⟨preT_toAc hT, ht, hL.n0, hL.n1, hL.sa0, hL.se0, hL.so0, hL.sa1, hL.se1, hL.so1, hL.a0, hL.e0, hL.o0,
    (by show s.q * sa < 2 ^ 31; omega), (by show s.q * se < 2 ^ 31; omega),
    (by show s.q * so < 2 ^ 31; omega),
    (by show a + 2 * (s.q * sa) + 2 * W + 64 < 2 ^ 62; omega),
    (by show e + 2 * (s.q * se) + 2 * W + 64 < 2 ^ 62; omega),
    (by show o + 2 * (s.q * so) + 2 * W + 64 < 2 ^ 62; omega)⟩⟩

theorem regMap (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 36) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envIT (shape a b e o n W T sa sb se so c i)) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envIT_sound hL c i) (fun a w z h => by simp [envIT] at h) x h

end


/-! ## Each thread's path -/

def thTbl (S : Sh3) : List (SymTerm × Bool) :=
  if S.abH.T ≤ S.abH.t then exitTbl else if S.abH.n ≤ S.abH.r then skipTbl else workTbl

def thW (u : SymTerm → SymTerm → SymTerm → SymTerm) (S : Sh3) : List SymGlobalWrite :=
  if S.abH.T ≤ S.abH.t then [] else if S.abH.n ≤ S.abH.r then [] else workW u

def thR (S : Sh3) : List SymGlobalRead :=
  if S.abH.T ≤ S.abH.t then [] else if S.abH.n ≤ S.abH.r then [] else workR

theorem thRun (hP : PathsOk bd u) (s : Sh3) :
    checkRun (runWith bd (thTbl s)) (thW u s) (thR s) [] [] = true := by
  unfold thTbl thW thR
  split_ifs
  · exact hP.exit
  · exact hP.skip
  · exact hP.work

def thRes (bd : Stmt) (s : Sh3) : PureExecResult := (runWith bd (thTbl s)).getD ⟨{}, [], [], [], [], false⟩

theorem thRes_spec (hP : PathsOk bd u) (s : Sh3) :
    runWith bd (thTbl s) = some (thRes bd s) ∧ (thRes bd s).writes = thW u s ∧ (thRes bd s).reads = thR s ∧
      (thRes bd s).stvBases = [] ∧ (thRes bd s).iteGuards = [] := by
  obtain ⟨x, hx, hw, hr, hb, hg⟩ := of_checkRun (thRun hP s)
  unfold thRes; rw [hx]; exact ⟨rfl, hw, hr, hb, hg⟩

/-- The value a working thread stores. -/
def val (u : SymTerm → SymTerm → SymTerm → SymTerm) : SymTerm := u (cell16 n41) (cell16 n48) (cell16 n55)

/-- Reads stay in the inputs' rows. -/
def InRows (S : Sh3) (x : ℤ) (w : Width) : Prop :=
  (S.abH.A ≤ x ∧ x + w.bytes ≤ S.abH.A + 2 * S.abH.W) ∨ (S.abH.B ≤ x ∧ x + w.bytes ≤ S.abH.B + 2 * S.abH.W) ∨
    (S.CH ≤ x ∧ x + w.bytes ≤ S.CH + 2 * S.abH.W)

theorem workR_mem {S : Sh3} (h : PreW3 S) {rd : SymGlobalRead} (hm : rd ∈ workR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envIT S) = some x ∧ InRows S x rd.width := by
  have hr := rFacts h.1
  simp only [workR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨rfl, _, e41 h.1, Or.inl (by simp only [Width.bytes]; constructor <;> omega)⟩
  · exact ⟨rfl, _, e48 h.1, Or.inr (Or.inl (by simp only [Width.bytes]; constructor <;> omega))⟩
  · exact ⟨rfl, _, e55 h.2, Or.inr (Or.inr (by simp only [Width.bytes]; constructor <;> omega))⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

theorem thTbl_sound (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (shape a b e o n W T sa sb se so c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 hT)
  have e19v := evalV hL M₀ c i (e19 hT hL.n0 hL.n1)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · simp only [skipTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [e19v]; simp only [shape] at h2 ⊢; simp [h2]
  · simp only [workTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [e19v]; simp only [shape] at h2 ⊢; simp [h2]

/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW u (shape a b e o n W T sa sb se so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (shape a b e o n W T sa sb se so c i).abH.t < T ∧ (shape a b e o n W T sa sb se so c i).abH.r < n ∧ sw.width = .w16 ∧
      (x : ℤ) = (shape a b e o n W T sa sb se so c i).abH.P + 2 * (shape a b e o n W T sa sb se so c i).abH.r ∧
      sw.val = val u := by
  have hTT : (shape a b e o n W T sa sb se so c i).abH.T = T := rfl
  have hnn : (shape a b e o n W T sa sb se so c i).abH.n = n := rfl
  unfold thW at hsw
  split_ifs at hsw with h1 h2
  · cases hsw
  · cases hsw
  · have hW := preW hL c i (by omega)
    simp only [workW, List.mem_cons, List.not_mem_nil, or_false] at hsw
    subst hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i (e34 hW.1), Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, by omega, rfl, hx.symm, rfl⟩

local notation "SH" c:max i:max => (shape a b e o n W T sa sb se so c i)

/-- Bytes of a thread's write: its element of its row, inside the row's first `n` elements. -/
theorem write_range (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW u (shape a b e o n W T sa sb se so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).abH.t < T ∧ o + 2 * ((SH c i).abH.q * so) + 2 * (SH c i).abH.r = x ∧ sw.width.bytes = 2 ∧
      (x : ℤ) + 2 ≤ o + 2 * ((SH c i).abH.q * so) + 2 * n ∧ (SH c i).abH.r < W := by
  obtain ⟨ht, hrn, hw, hx, _⟩ := write_loc hL M₀ c i hsw hrun
  have hP : (SH c i).abH.P = o + 2 * ((SH c i).abH.q * so) := rfl
  have hW := preW hL c i ht
  have hr := rFacts hW.1
  have hWW : (SH c i).abH.W = W := rfl
  rw [hP] at hx; rw [hw]
  refine ⟨ht, hx.symm, rfl, by omega, by omega⟩

/-- Two writes that overlap are the same write of the same thread. -/
theorem write_overlap (hL : V1HTLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW u (shape a b e o n W T sa sb se so c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW u (shape a b e o n W T sa sb se so c₂ i₂)) {x₂ : ℕ}
    (hr₂ : sw₂.RunsAt (gridEnvV L E.ntid c₂ i₂) M₀ x₂)
    (hov : x₁ < x₂ + sw₂.width.bytes ∧ x₂ < x₁ + sw₁.width.bytes) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ sw₁.width = sw₂.width ∧ sw₁.val = sw₂.val := by
  obtain ⟨ht₁, a₁, w₁, e₁, rW₁⟩ := write_range hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨ht₂, a₂, w₂, e₂, rW₂⟩ := write_range hL M₀ c₂ i₂ h₂ hr₂
  obtain ⟨-, rn₁, -, -, v₁⟩ := write_loc hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨-, rn₂, -, -, v₂⟩ := write_loc hL M₀ c₂ i₂ h₂ hr₂
  have hq₁ := qW (preT hL c₁ i₁)
  have hq₂ := qW (preT hL c₂ i₂)
  have rf₁ := rFacts (preW hL c₁ i₁ ht₁).1
  have rf₂ := rFacts (preW hL c₂ i₂ ht₂).1
  have hso := hL.so0
  rw [w₁, w₂] at hov
  -- same row
  have hqq : (SH c₁ i₁).abH.q = (SH c₂ i₂).abH.q := by
    rcases hL.rows with hrows | hTW
    swap
    · have hTT : (SH c₁ i₁).abH.T = T := rfl
      have t1 := hq₁.2.2.2.2.2.2.1; have t2 := hq₂.2.2.2.2.2.2.1
      show (SH c₁ i₁).abH.t / W = (SH c₂ i₂).abH.t / W
      rw [Int.ediv_eq_zero_of_lt t1 (by omega), Int.ediv_eq_zero_of_lt t2 (by omega)]
    rcases lt_trichotomy (SH c₁ i₁).abH.q (SH c₂ i₂).abH.q with hlt | heq | hgt
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₁ i₁).abH.q + 1 ≤ (SH c₂ i₂).abH.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
    · exact heq
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₂ i₂).abH.q + 1 ≤ (SH c₁ i₁).abH.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
  -- same window
  have hrr : (SH c₁ i₁).abH.r = (SH c₂ i₂).abH.r := by rw [hqq] at a₁; omega
  have htt : (SH c₁ i₁).abH.t = (SH c₂ i₂).abH.t := by
    have e1 := hq₁.2.2.1; have e2 := hq₂.2.2.1
    have hW1 : (SH c₁ i₁).abH.W = (SH c₂ i₂).abH.W := rfl
    rw [e1, e2, hqq, hrr, hW1]
  obtain ⟨hc, hi⟩ := t_eq c₁ c₂ i₁ i₂ i₁.isLt i₂.isLt htt
  have hc' : c₁ = c₂ := Fin.ext hc
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hc' hi'
  refine ⟨rfl, rfl, by omega, ?_, v₁.trans v₂.symm⟩
  obtain ⟨-, -, ww₁, -, -⟩ := write_loc hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨-, -, ww₂, -, -⟩ := write_loc hL M₀ c₁ i₁ h₂ hr₂
  rw [ww₁, ww₂]

end
end Sol.V1HT
