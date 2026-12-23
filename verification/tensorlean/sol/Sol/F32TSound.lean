import Sol.F32TPaths
import Sol.F32TEval
import Sol.F32Sound

/-! # Per-thread soundness for the fp32 three-input kernel, symbolic shapes

The two-input proof (`F32Sound.lean`) with a third input. A thread's shape `S : Sh3` gives the
two-input shapes `S.ab` and `S.ac`, so the two-input address lemmas apply (`F32TEval.lean`). In Lean
the third input's pointer and stride are `e` and `se`, which keeps `c` for the CTA index. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32T
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun t_eq cell32 lo64 hi64)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value function. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm → SymTerm}

def pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
def addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
/-- A term that uses every parameter as an integer (marks them as integer parameters). -/
def paramSum : SymTerm :=
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w64) (addB (pv 24 .w64) (addB (pv 32 .w32)
    (addB (pv 36 .w32) (addB (pv 40 .w32) (addB (pv 44 .w32) (addB (pv 48 .w32) (addB (pv 52 .w32)
      (addB (pv 56 .w32) (pv 60 .w32)))))))))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. The third input is `e`
with row stride `se`. -/
structure F32TLaunch (L : Launch 𝕜) (G : ℕ) (a b e o n W T p44 sa sb se so : ℤ) : Prop where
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
  sa4 : sa % 4 = 0
  sb4 : sb % 4 = 0
  se4 : se % 4 = 0
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  b16 : b % 16 = 0
  e16 : e % 16 = 0
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qe : (T / W) * se < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 16 * W + 64 < 2 ^ 62
  eEnd : e + 4 * ((T / W) * se) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepE : e + 4 * ((T / W) * se) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ e

/-- The thread facts hold for both views of a shape. -/
theorem preT_toAc {S : Sh3} (h : PreT S.ab) : PreT S.ac := ⟨h.tid0, h.tid1, h.cx0, h.t1, h.T0, h.T1, h.W1, h.W2⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

def shape3 (a b e o n W T sa sb se so : ℤ) (c i : ℕ) : Sh3 := ⟨c, i, a, b, e, o, n, W, T, sa, sb, se, so⟩

local notation "SH" c:max i:max => (shape3 a b e o n W T sa sb se so c i)

theorem cta_lt (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envIT_sound (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envIT (SH c i) v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
  have hc := cta_lt hL c
  intro v z h
  unfold envIT at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shape3] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pa | exact hL.pb | exact hL.pe | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.psa | exact hL.psb | exact hL.pse | exact hL.pso)

theorem preT (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (SH c i).ab := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shape3, Sh3.ab], by simp [shape3, Sh3.ab]; omega, by simp [shape3, Sh3.ab], ?_, hL.T0, hL.T1,
    hL.W1, hL.W2⟩
  simp only [Sh.t, shape3, Sh3.ab]; omega


/-- What a thread with work needs, for both two-input views of its shape. -/
def PreW3 (S : Sh3) : Prop := PreW S.ab ∧ PreW S.ac

theorem preW (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH c i).ab.t < T) : PreW3 (SH c i) := by
  have hT := preT hL c i
  set s := (SH c i).ab with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have ma := Int.mul_le_mul_of_nonneg_right hqle hL.sa0
  have mb := Int.mul_le_mul_of_nonneg_right hqle hL.sb0
  have me := Int.mul_le_mul_of_nonneg_right hqle hL.se0
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qa; have := hL.qb; have := hL.qe; have := hL.qo; have := hL.aEnd; have := hL.bEnd
  have := hL.eEnd; have := hL.oEnd
  have hsq : (SH c i).ac.q = s.q := rfl
  refine ⟨⟨hT, ht, hL.n0, hL.n1, hL.sa0, hL.sb0, hL.so0, hL.sa4, hL.sb4, hL.so4, hL.a0, hL.b0, hL.o0,
    hL.a16, hL.b16, hL.o16, hL.sa1, hL.sb1, hL.so1, (by show s.q * sa < 2 ^ 31; omega),
    (by show s.q * sb < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    (by show a + 4 * (s.q * sa) + 16 * W + 64 < 2 ^ 62; omega),
    (by show b + 4 * (s.q * sb) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩,
    ⟨preT_toAc hT, ht, hL.n0, hL.n1, hL.sa0, hL.se0, hL.so0, hL.sa4, hL.se4, hL.so4, hL.a0, hL.e0, hL.o0,
    hL.a16, hL.e16, hL.o16, hL.sa1, hL.se1, hL.so1, (by show s.q * sa < 2 ^ 31; omega),
    (by show s.q * se < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    (by show a + 4 * (s.q * sa) + 16 * W + 64 < 2 ^ 62; omega),
    (by show e + 4 * (s.q * se) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩⟩

theorem regMap (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 36) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envIT (SH c i)) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envIT_sound hL c i) (fun a w z h => by simp [envIT] at h) x h

end

/-! ## Path records -/

theorem chk_tail (hP : PathsOk bd ut) (m : Nat) (hm : m ≤ 3) :
    checkRun (runWith bd (tailTbl m)) ((tailW ut).take m) (tailR.take (3 * m)) [] [] = true := by
  interval_cases m
  · exact hP.tail0
  · exact hP.tail1
  · exact hP.tail2
  · exact hP.tail3

def vecVals (ut : SymTerm → SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (lo64 n52) (lo64 n61) (lo64 n69), ut (hi64 n52) (hi64 n61) (hi64 n69),
    ut (lo64 n79) (lo64 n80) (lo64 n81), ut (hi64 n79) (hi64 n80) (hi64 n81)]
def tailVals (ut : SymTerm → SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (cell32 n52) (cell32 n61) (cell32 n69), ut (cell32 n101) (cell32 n102) (cell32 n103),
    ut (cell32 n79) (cell32 n80) (cell32 n81), ut (cell32 n106) (cell32 n107) (cell32 n108)]

theorem vecW_mem {S : Sh3} (h : PreW S.ab) {sw : SymGlobalWrite} (hm : sw ∈ vecW ut) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
      sw.addr.eval (envIT S) = some (S.ab.P + 16 * S.ab.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals ut).getD j n10 := by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, 0, by norm_num, by rw [e75 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 1, by norm_num, by rw [e76 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 2, by norm_num, by rw [e77 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 3, by norm_num, by rw [e78 h]; ring_nf, rfl⟩

theorem tailW_mem {S : Sh3} (h : PreW S.ab) {m : Nat} {sw : SymGlobalWrite} (hm : sw ∈ (tailW ut).take m) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < m ∧ j < 4 ∧
      sw.addr.eval (envIT S) = some (S.ab.P + 16 * S.ab.r + 4 * (j : ℤ)) ∧ sw.val = (tailVals ut).getD j n10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have hj7 : j < 4 := by simp [tailW] at hj; omega
  have hjm : j < m := by simp at hj; omega
  refine ⟨?_, ?_, j, hjm, hj7, ?_⟩
  all_goals interval_cases j
  all_goals first
    | rfl
    | (refine ⟨?_, rfl⟩; simp only [tailW, List.getElem_cons_succ, List.getElem_cons_zero]
       first
        | (rw [e72 h]; ring_nf) | (rw [e100 h]; ring_nf) | (rw [e104 h]; ring_nf) | (rw [e105 h]; ring_nf))

/-! ## Reads stay in the inputs -/

def InRows (S : Sh3) (x : ℤ) (w : Width) : Prop :=
  (S.ab.A ≤ x ∧ x + w.bytes ≤ S.ab.A + 16 * S.ab.r + 16) ∨ (S.ab.B ≤ x ∧ x + w.bytes ≤ S.ab.B + 16 * S.ab.r + 16) ∨
    (S.C ≤ x ∧ x + w.bytes ≤ S.C + 16 * S.ab.r + 16)

theorem vecR_mem {S : Sh3} (h : PreW3 S) {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envIT S) = some x ∧ InRows S x rd.width := by
  have hr := rFacts h.1
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e52 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e79 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e61 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e80 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e69 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e81 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩

theorem tailR_mem {S : Sh3} (h : PreW3 S) {m : Nat} {rd : SymGlobalRead} (hm : rd ∈ tailR.take (3 * m)) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envIT S) = some x ∧ InRows S x rd.width := by
  have hr := rFacts h.1
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e52 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e61 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e69 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e101 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e102 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e103 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e79 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e80 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e81 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e106 h.1, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e107 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨rfl, _, e108 h.2, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩

/-! ## Each thread's path -/

def tailLen (S : Sh3) : Nat := (S.ab.n - 4 * S.ab.r).toNat

def thTbl (S : Sh3) : List (SymTerm × Bool) :=
  if S.ab.T ≤ S.ab.t then exitTbl else if 4 * S.ab.r + 4 ≤ S.ab.n then vecTbl else tailTbl (tailLen S)

def thW (ut : SymTerm → SymTerm → SymTerm → SymTerm) (S : Sh3) : List SymGlobalWrite :=
  if S.ab.T ≤ S.ab.t then [] else if 4 * S.ab.r + 4 ≤ S.ab.n then vecW ut else (tailW ut).take (tailLen S)

def thR (S : Sh3) : List SymGlobalRead :=
  if S.ab.T ≤ S.ab.t then [] else if 4 * S.ab.r + 4 ≤ S.ab.n then vecR else tailR.take (3 * tailLen S)

def thB (S : Sh3) : List SymStvBase :=
  if S.ab.T ≤ S.ab.t then [] else if 4 * S.ab.r + 4 ≤ S.ab.n then vecB else []

theorem tailLen_le {S : Sh3} (h : PreT S.ab) (hn : ¬ 4 * S.ab.r + 4 ≤ S.ab.n) : tailLen S ≤ 3 := by
  unfold tailLen; omega

theorem thRun (hP : PathsOk bd ut) {S : Sh3} (h : PreT S.ab) :
    checkRun (runWith bd (thTbl S)) (thW ut S) (thR S) (thB S) [] = true := by
  unfold thTbl thW thR thB
  split_ifs with h1 h2
  · exact hP.exit
  · exact hP.vec
  · exact chk_tail hP _ (tailLen_le h h2)

def thRes (bd : Stmt) (S : Sh3) : PureExecResult := (runWith bd (thTbl S)).getD ⟨{}, [], [], [], [], false⟩

theorem thRes_spec (hP : PathsOk bd ut) {S : Sh3} (h : PreT S.ab) :
    runWith bd (thTbl S) = some (thRes bd S) ∧ (thRes bd S).writes = thW ut S ∧ (thRes bd S).reads = thR S ∧
      (thRes bd S).stvBases = thB S ∧ (thRes bd S).iteGuards = [] := by
  obtain ⟨x, hx, hw, hr, hb, hg⟩ := of_checkRun (thRun hP h)
  unfold thRes; rw [hx]; exact ⟨rfl, hw, hr, hb, hg⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b e o n W T p44 sa sb se so : ℤ}

local notation "SH" c:max i:max => (shape3 a b e o n W T sa sb se so c i)

theorem thTbl_sound (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (SH c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 hT)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL c i (by have hTT : (SH c i).ab.T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW.1)]; simp; omega
    · exact evalV hL M₀ c i (e55 hW.1)
    · exact evalV hL M₀ c i (e63 hW.1)
    · exact evalV hL M₀ c i (e71 hW.2)
  · have hW := preW hL c i (by have hTT : (SH c i).ab.T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW.1)]; simp; omega
    · have hm : tailLen (SH c i) ≤ j ↔ (SH c i).ab.n ≤ 4 * (SH c i).ab.r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ c i (e83 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e88 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e93 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e99 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)

/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (SH c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).ab.t < T ∧
    ((4 * (SH c i).ab.r + 4 ≤ n ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
        (x : ℤ) = (SH c i).ab.P + 16 * (SH c i).ab.r + 4 * j ∧ sw.val = (vecVals ut).getD j n10) ∨
     (n < 4 * (SH c i).ab.r + 4 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < tailLen (SH c i) ∧ j < 4 ∧
        (x : ℤ) = (SH c i).ab.P + 16 * (SH c i).ab.r + 4 * j ∧ sw.val = (tailVals ut).getD j n10)) := by
  have hTT : (SH c i).ab.T = T := rfl
  have hnn : (SH c i).ab.n = n := rfl
  unfold thW at hsw
  split_ifs at hsw with h1 h2
  · cases hsw
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, ha, hv⟩ := vecW_mem hW.1 hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inl ⟨by omega, hw, j, hj, hx.symm, hv⟩⟩
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, hj7, ha, hv⟩ := tailW_mem hW.1 hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inr ⟨by omega, hw, j, hj, hj7, hx.symm, hv⟩⟩

/-- Bytes of a thread's write: inside its row's first `n` elements, inside its window. -/
theorem write_range (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (SH c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).ab.t < T ∧ o + 4 * ((SH c i).ab.q * so) + 16 * (SH c i).ab.r ≤ x ∧
      (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).ab.q * so) + 16 * (SH c i).ab.r + 16 ∧
      (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).ab.q * so) + 4 * n ∧ sw.width.bytes ≤ 4 := by
  obtain ⟨ht, hc⟩ := write_loc hL M₀ c i hsw hrun
  have hP : (SH c i).ab.P = o + 4 * ((SH c i).ab.q * so) := rfl
  have hnn : (SH c i).ab.n = n := rfl
  have hW := preW hL c i ht
  have hr := rFacts hW.1
  have hq := qW hW.1.toPreT
  rcases hc with ⟨h8, hw, j, hj, hx, _⟩ | ⟨h8, hw, j, hj, hj7, hx, _⟩
  · rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega
  · have : (j : ℤ) < n - 4 * (SH c i).ab.r := by
      have : (j : ℤ) < (tailLen (SH c i) : ℤ) := by exact_mod_cast hj
      unfold tailLen at this; omega
    rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega

/-- Two writes that overlap are the same write of the same thread. -/
theorem write_overlap (hL : F32TLaunch L G a b e o n W T p44 sa sb se so) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW ut (SH c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW ut (SH c₂ i₂)) {x₂ : ℕ}
    (hr₂ : sw₂.RunsAt (gridEnvV L E.ntid c₂ i₂) M₀ x₂)
    (hov : x₁ < x₂ + sw₂.width.bytes ∧ x₂ < x₁ + sw₁.width.bytes) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ sw₁.width = sw₂.width ∧ sw₁.val = sw₂.val := by
  obtain ⟨ht₁, a₁, b₁, e₁, _⟩ := write_range hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨ht₂, a₂, b₂, e₂, _⟩ := write_range hL M₀ c₂ i₂ h₂ hr₂
  have hq₁ := qW (preT hL c₁ i₁)
  have hq₂ := qW (preT hL c₂ i₂)
  have hso := hL.so0
  -- same row
  have hqq : (SH c₁ i₁).ab.q = (SH c₂ i₂).ab.q := by
    rcases hL.rows with hrows | hTW
    swap
    · have t1 := hq₁.2.2.2.2.2.2.1; have t2 := hq₂.2.2.2.2.2.2.1
      show (SH c₁ i₁).ab.t / W = (SH c₂ i₂).ab.t / W
      rw [Int.ediv_eq_zero_of_lt t1 (by omega), Int.ediv_eq_zero_of_lt t2 (by omega)]
    rcases lt_trichotomy (SH c₁ i₁).ab.q (SH c₂ i₂).ab.q with hlt | heq | hgt
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₁ i₁).ab.q + 1 ≤ (SH c₂ i₂).ab.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
    · exact heq
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₂ i₂).ab.q + 1 ≤ (SH c₁ i₁).ab.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
  -- same window
  have hrr : (SH c₁ i₁).ab.r = (SH c₂ i₂).ab.r := by rw [hqq] at a₁ b₁; omega
  have htt : (SH c₁ i₁).ab.t = (SH c₂ i₂).ab.t := by
    have e1 := hq₁.2.2.1; have e2 := hq₂.2.2.1
    have hW1 : (SH c₁ i₁).ab.W = (SH c₂ i₂).ab.W := rfl
    rw [e1, e2, hqq, hrr, hW1]
  obtain ⟨hc, hi⟩ := t_eq c₁ c₂ i₁ i₂ i₁.isLt i₂.isLt htt
  have hc' : c₁ = c₂ := Fin.ext hc
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hc' hi'
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨_, l₁⟩ := write_loc hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨_, l₂⟩ := write_loc hL M₀ c₁ i₁ h₂ hr₂
  rcases l₁ with ⟨g₁, w₁, j₁, hj₁, hx₁, v₁⟩ | ⟨g₁, w₁, j₁, hj₁, hj₁', hx₁, v₁⟩ <;>
  rcases l₂ with ⟨g₂, w₂, j₂, hj₂, hx₂, v₂⟩ | ⟨g₂, w₂, j₂, hj₂, hj₂', hx₂, v₂⟩
  · rw [w₁, w₂] at hov; simp only [Width.bytes] at hov
    have : j₁ = j₂ := by omega
    subst this; exact ⟨by omega, w₁.trans w₂.symm, v₁.trans v₂.symm⟩
  · omega
  · omega
  · rw [w₁, w₂] at hov; simp only [Width.bytes] at hov
    have : j₁ = j₂ := by omega
    subst this; exact ⟨by omega, w₁.trans w₂.symm, v₁.trans v₂.symm⟩

end
end Sol.F32T
