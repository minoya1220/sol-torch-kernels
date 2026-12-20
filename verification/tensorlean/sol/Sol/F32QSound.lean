import Sol.F32QPaths
import Sol.F32QEval
import Sol.F32OSound

/-! # Per-thread soundness for the fp32 one-input kernel with two outer dimensions, symbolic shapes

The one-outer-dimension one-input proof (`F32USound.lean`) with per-thread shapes as in the two-input
kernel with two outer dimensions (`F32OSound.lean`): thread `(c, i)`'s shape has its input row start as
input pointer and input stride 0, with the second input's fields copies of the first's (`shapeQ`,
`xQ`), so the two-input kernel's lemmas apply (`F32QEval.lean`). The input and the output must be
aligned, and the output must be dense across the outer dimensions (`so1 = S0 so`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32Q
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B PreT PreW qW mkDec mkDec_sound checkRun
  of_checkRun t_eq cell32 lo64 hi64)
open Sol.F32O (Ext envIO off OkO PreWO rowq rFactsO ptrFactsO off_le off_mod4)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm}

def pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
def addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
/-- A term that uses every parameter as an integer (marks them as integer parameters). -/
def paramSum : SymTerm :=
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w32) (addB (pv 20 .w32) (addB (pv 24 .w32)
    (addB (pv 28 .w32) (addB (pv 32 .w32) (addB (pv 36 .w32) (addB (pv 40 .w32) (addB (pv 44 .w32)
    (pv 48 .w32))))))))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. `S0`, `S1` are the outer
sizes; row `q` of a tensor starts at `ptr + 4 ((q mod S0) s0 + (q / S0) s1)`. The output is dense across
the outer dimensions (`so1 = S0 so`). -/
structure F32QLaunch (L : Launch 𝕜) (G : ℕ) (a o n W T S0 S1 sa0 sa1 so so1 : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  po : MemRead.load L.param 8 .w64 = some (.int o)
  pn : MemRead.load L.param 16 .w32 = some (.int n)
  pW : MemRead.load L.param 20 .w32 = some (.int W)
  pT : MemRead.load L.param 24 .w32 = some (.int T)
  pS0 : MemRead.load L.param 28 .w32 = some (.int S0)
  pS1 : MemRead.load L.param 32 .w32 = some (.int S1)
  psa0 : MemRead.load L.param 36 .w32 = some (.int sa0)
  psa1 : MemRead.load L.param 40 .w32 = some (.int sa1)
  pso : MemRead.load L.param 44 .w32 = some (.int so)
  pso1 : MemRead.load L.param 48 .w32 = some (.int so1)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  S01 : 1 ≤ S0
  S02 : S0 < 2 ^ 31
  S10 : 0 ≤ S1
  S11 : S1 < 2 ^ 32
  sa00 : 0 ≤ sa0
  sa01 : sa0 < 2 ^ 31
  sa10 : 0 ≤ sa1
  sa11 : sa1 < 2 ^ 31
  so0 : 0 ≤ so
  so1' : so < 2 ^ 31
  so10 : 0 ≤ so1
  so11 : so1 < 2 ^ 31
  sa04 : sa0 % 4 = 0
  sa14 : sa1 % 4 = 0
  so4 : so % 4 = 0
  so1e : so1 = S0 * so
  a0 : 0 ≤ a
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  o16 : o % 16 = 0
  qa : (S0 - 1) * sa0 + ((T / W) / S0) * sa1 < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((S0 - 1) * sa0 + ((T / W) / S0) * sa1) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a

/-- Thread `(c, i)`'s shape: its input row start as both input pointers, input strides 0. -/
def shapeQ (a o n W T S0 sa0 sa1 so : ℤ) (c i : ℕ) : Sh :=
  ⟨c, i, a + 4 * off S0 sa0 sa1 (rowq W c i), a + 4 * off S0 sa0 sa1 (rowq W c i), o, n, W, T, 0, 0, so⟩

/-- The launch constants a shape does not hold (the second input's are copies of the first's). -/
def xQ (a S0 sa0 sa1 so1 : ℤ) : Ext := ⟨a, a, S0, sa0, sa1, sa0, sa1, so1⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T S0 S1 sa0 sa1 so so1 : ℤ}


theorem cta_lt (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envIQ_sound (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envIQ (shapeQ a o n W T S0 sa0 sa1 so c i) (xQ a S0 sa0 sa1 so1) v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
  have hc := cta_lt hL c
  intro v z h
  unfold envIQ at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shapeQ, xQ] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pa | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.pS0 | exact hL.psa0 | exact hL.psa1 | exact hL.pso | exact hL.pso1)


theorem preT (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (shapeQ a o n W T S0 sa0 sa1 so c i) := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shapeQ], by simp [shapeQ]; omega, by simp [shapeQ], ?_, hL.T0, hL.T1, hL.W1, hL.W2⟩
  simp only [Sh.t, shapeQ]; omega

theorem preW (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shapeQ a o n W T S0 sa0 sa1 so c i).t < T) :
    PreWO (shapeQ a o n W T S0 sa0 sa1 so c i) (xQ a S0 sa0 sa1 so1) := by
  have hT := preT hL c i
  set s := shapeQ a o n W T S0 sa0 sa1 so c i with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have hsq : s.q = rowq W c i := rfl
  have oa := off_le (s0 := sa0) (s1 := sa1) hL.S01 hL.sa00 hL.sa10 hq.1 hqle
  have ma := off_mod4 (S0 := S0) (q := s.q) hL.sa04 hL.sa14
  rw [hsq] at oa ma
  have := hL.qa; have := hL.qo; have := hL.aEnd; have := hL.oEnd
  have := hL.a16; have := hL.a0
  have hsa : s.a = a + 4 * off S0 sa0 sa1 (rowq W c i) := rfl
  have hsb : s.b = a + 4 * off S0 sa0 sa1 (rowq W c i) := rfl
  refine ⟨⟨hT, ht, hL.n0, hL.n1, le_refl 0, le_refl 0, hL.so0, rfl, rfl, hL.so4, by omega, by omega, hL.o0,
    by omega, by omega, hL.o16, (by show (0 : ℤ) < 2 ^ 31; norm_num), (by show (0 : ℤ) < 2 ^ 31; norm_num),
    hL.so1', (by show s.q * 0 < 2 ^ 31; simp), (by show s.q * 0 < 2 ^ 31; simp),
    (by show s.q * so < 2 ^ 31; omega),
    (by show s.a + 4 * (s.q * 0) + 16 * W + 64 < 2 ^ 62; simp only [mul_zero, add_zero]; omega),
    (by show s.b + 4 * (s.q * 0) + 16 * W + 64 < 2 ^ 62; simp only [mul_zero, add_zero]; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩, ?_⟩
  exact ⟨hL.S01, hL.S02, hL.sa00, hL.sa01, hL.sa10, hL.sa11, hL.sa00, hL.sa01, hL.sa10, hL.sa11,
    hL.so10, hL.so11, hL.so1e, by show off S0 sa0 sa1 s.q < 2 ^ 31; rw [hsq]; omega,
    by show off S0 sa0 sa1 s.q < 2 ^ 31; rw [hsq]; omega, hL.a0, hL.a0, rfl, rfl, rfl, rfl⟩

theorem regMap (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite2 20 28) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite2 (z₁ := W) (z₂ := S0) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega) (by simp only [gridEnvV, threadEnv]; exact hL.pS0) hL.S01 hL.S02

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envIQ (shapeQ a o n W T S0 sa0 sa1 so c i) (xQ a S0 sa0 sa1 so1)) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envIQ_sound hL c i) (fun a w z h => by simp [envIQ] at h) x h

end

/-! ## Path records -/

theorem chk_tail (hP : PathsOk bd ut) (m : Nat) (hm : m ≤ 3) :
    checkRun (runWith bd (tailTbl m)) ((tailW ut).take m) (tailR.take m) [] [] = true := by
  interval_cases m
  · exact hP.tail0
  · exact hP.tail1
  · exact hP.tail2
  · exact hP.tail3


def vecVals (ut : SymTerm → SymTerm) : List SymTerm :=
  [ut (lo64 n62), ut (hi64 n62), ut (lo64 n73), ut (hi64 n73)]
def tailVals (ut : SymTerm → SymTerm) : List SymTerm :=
  [ut (cell32 n62), ut (cell32 n93), ut (cell32 n73), ut (cell32 n96)]

theorem vecW_mem {s : Sh} {X : Ext} (h : PreWO s X) {sw : SymGlobalWrite} (hm : sw ∈ vecW ut) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
      sw.addr.eval (envIQ s X) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals ut).getD j n10 := by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, 0, by norm_num, by rw [e69 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 1, by norm_num, by rw [e70 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 2, by norm_num, by rw [e71 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 3, by norm_num, by rw [e72 h]; ring_nf, rfl⟩

theorem tailW_mem {s : Sh} {X : Ext} (h : PreWO s X) {m : Nat} {sw : SymGlobalWrite} (hm : sw ∈ (tailW ut).take m) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < m ∧ j < 4 ∧
      sw.addr.eval (envIQ s X) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (tailVals ut).getD j n10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have hj7 : j < 4 := by simp [tailW] at hj; omega
  have hjm : j < m := by simp at hj; omega
  refine ⟨?_, ?_, j, hjm, hj7, ?_⟩
  all_goals interval_cases j
  all_goals first
    | rfl
    | (refine ⟨?_, rfl⟩; simp only [tailW, List.getElem_cons_succ, List.getElem_cons_zero]
       first
        | (rw [e66 h]; ring_nf) | (rw [e92 h]; ring_nf) | (rw [e94 h]; ring_nf) | (rw [e95 h]; ring_nf))

/-! ## Reads stay in the inputs -/

def InRows (s : Sh) (x : ℤ) (w : Width) : Prop :=
  s.A ≤ x ∧ x + w.bytes ≤ s.A + 16 * s.r + 16

theorem vecR_mem {s : Sh} {X : Ext} (h : PreWO s X) {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envIQ s X) = some x ∧ InRows s x rd.width := by
  have hr := rFactsO h
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, _, e62 h, by simp only [InRows, Width.bytes]; omega⟩
  · exact ⟨rfl, _, e73 h, by simp only [InRows, Width.bytes]; omega⟩

theorem tailR_mem {s : Sh} {X : Ext} (h : PreWO s X) {m : Nat} {rd : SymGlobalRead} (hm : rd ∈ tailR.take m) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envIQ s X) = some x ∧ InRows s x rd.width := by
  have hr := rFactsO h
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e62 h, by simp only [InRows, Width.bytes]; omega⟩
  · exact ⟨rfl, _, e93 h, by simp only [InRows, Width.bytes]; omega⟩
  · exact ⟨rfl, _, e73 h, by simp only [InRows, Width.bytes]; omega⟩
  · exact ⟨rfl, _, e96 h, by simp only [InRows, Width.bytes]; omega⟩

/-! ## Each thread's path -/

def tailLen (s : Sh) : Nat := (s.n - 4 * s.r).toNat

def thTbl (s : Sh) : List (SymTerm × Bool) :=
  if s.T ≤ s.t then exitTbl else if 4 * s.r + 4 ≤ s.n then vecTbl else tailTbl (tailLen s)

def thW (ut : SymTerm → SymTerm) (s : Sh) : List SymGlobalWrite :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecW ut else (tailW ut).take (tailLen s)

def thR (s : Sh) : List SymGlobalRead :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecR else tailR.take (tailLen s)

def thB (s : Sh) : List SymStvBase :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecB else []

theorem tailLen_le {s : Sh} (h : PreT s) (hn : ¬ 4 * s.r + 4 ≤ s.n) : tailLen s ≤ 3 := by
  unfold tailLen; omega

theorem thRun (hP : PathsOk bd ut) {s : Sh} (h : PreT s) :
    checkRun (runWith bd (thTbl s)) (thW ut s) (thR s) (thB s) [] = true := by
  unfold thTbl thW thR thB
  split_ifs with h1 h2
  · exact hP.exit
  · exact hP.vec
  · exact chk_tail hP _ (tailLen_le h h2)

def thRes (bd : Stmt) (s : Sh) : PureExecResult := (runWith bd (thTbl s)).getD ⟨{}, [], [], [], [], false⟩

theorem thRes_spec (hP : PathsOk bd ut) {s : Sh} (h : PreT s) :
    runWith bd (thTbl s) = some (thRes bd s) ∧ (thRes bd s).writes = thW ut s ∧ (thRes bd s).reads = thR s ∧
      (thRes bd s).stvBases = thB s ∧ (thRes bd s).iteGuards = [] := by
  obtain ⟨x, hx, hw, hr, hb, hg⟩ := of_checkRun (thRun hP h)
  unfold thRes; rw [hx]; exact ⟨rfl, hw, hr, hb, hg⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a o n W T S0 S1 sa0 sa1 so so1 : ℤ}

theorem thTbl_sound (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (shapeQ a o n W T S0 sa0 sa1 so c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 (x := xQ a S0 sa0 sa1 so1) hT)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL c i (by have hTT : (shapeQ a o n W T S0 sa0 sa1 so c i).T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e53 hW)]; simp; omega
    · exact evalV hL M₀ c i (e65 hW)
  · have hW := preW hL c i (by have hTT : (shapeQ a o n W T S0 sa0 sa1 so c i).T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e53 hW)]; simp; omega
    · have hm : tailLen (shapeQ a o n W T S0 sa0 sa1 so c i) ≤ j ↔ (shapeQ a o n W T S0 sa0 sa1 so c i).n ≤ 4 * (shapeQ a o n W T S0 sa0 sa1 so c i).r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ c i (e75 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e80 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e85 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e91 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)


/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (shapeQ a o n W T S0 sa0 sa1 so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (shapeQ a o n W T S0 sa0 sa1 so c i).t < T ∧
    ((4 * (shapeQ a o n W T S0 sa0 sa1 so c i).r + 4 ≤ n ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
        (x : ℤ) = (shapeQ a o n W T S0 sa0 sa1 so c i).P + 16 * (shapeQ a o n W T S0 sa0 sa1 so c i).r + 4 * j ∧
        sw.val = (vecVals ut).getD j n10) ∨
     (n < 4 * (shapeQ a o n W T S0 sa0 sa1 so c i).r + 4 ∧ sw.width = .w32 ∧ ∃ j : ℕ,
        j < tailLen (shapeQ a o n W T S0 sa0 sa1 so c i) ∧ j < 4 ∧
        (x : ℤ) = (shapeQ a o n W T S0 sa0 sa1 so c i).P + 16 * (shapeQ a o n W T S0 sa0 sa1 so c i).r + 4 * j ∧
        sw.val = (tailVals ut).getD j n10)) := by
  have hTT : (shapeQ a o n W T S0 sa0 sa1 so c i).T = T := rfl
  have hnn : (shapeQ a o n W T S0 sa0 sa1 so c i).n = n := rfl
  unfold thW at hsw
  split_ifs at hsw with h1 h2
  · cases hsw
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, ha, hv⟩ := vecW_mem hW hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inl ⟨by omega, hw, j, hj, hx.symm, hv⟩⟩
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, hj7, ha, hv⟩ := tailW_mem hW hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inr ⟨by omega, hw, j, hj, hj7, hx.symm, hv⟩⟩


local notation "SH" c:max i:max => (shapeQ a o n W T S0 sa0 sa1 so c i)

/-- Bytes of a thread's write: inside its row's first `n` elements, inside its window. -/
theorem write_range (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (shapeQ a o n W T S0 sa0 sa1 so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).t < T ∧ o + 4 * ((SH c i).q * so) + 16 * (SH c i).r ≤ x ∧ (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).q * so) + 16 * (SH c i).r + 16 ∧
      (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).q * so) + 4 * n ∧ sw.width.bytes ≤ 4 := by
  obtain ⟨ht, hc⟩ := write_loc hL M₀ c i hsw hrun
  have hP : (SH c i).P = o + 4 * ((SH c i).q * so) := rfl
  have hWW : (SH c i).W = W := rfl
  have hnn : (SH c i).n = n := rfl
  have hW := preW hL c i ht
  have hr := rFactsO hW
  have hq := qW hW.toPreT
  rcases hc with ⟨h8, hw, j, hj, hx, _⟩ | ⟨h8, hw, j, hj, hj7, hx, _⟩
  · rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega
  · have : (j : ℤ) < n - 4 * (SH c i).r := by
      have : (j : ℤ) < (tailLen (SH c i) : ℤ) := by exact_mod_cast hj
      unfold tailLen at this; omega
    rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega

/-- Two writes that overlap are the same write of the same thread. -/
theorem write_overlap (hL : F32QLaunch L G a o n W T S0 S1 sa0 sa1 so so1) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW ut (shapeQ a o n W T S0 sa0 sa1 so c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW ut (shapeQ a o n W T S0 sa0 sa1 so c₂ i₂)) {x₂ : ℕ}
    (hr₂ : sw₂.RunsAt (gridEnvV L E.ntid c₂ i₂) M₀ x₂)
    (hov : x₁ < x₂ + sw₂.width.bytes ∧ x₂ < x₁ + sw₁.width.bytes) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ sw₁.width = sw₂.width ∧ sw₁.val = sw₂.val := by
  obtain ⟨ht₁, a₁, b₁, e₁, _⟩ := write_range hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨ht₂, a₂, b₂, e₂, _⟩ := write_range hL M₀ c₂ i₂ h₂ hr₂
  have hq₁ := qW (preT hL c₁ i₁)
  have hq₂ := qW (preT hL c₂ i₂)
  have hso := hL.so0
  -- same row
  have hqq : (SH c₁ i₁).q = (SH c₂ i₂).q := by
    rcases hL.rows with hrows | hTW
    swap
    · have hTT : (SH c₁ i₁).T = T := rfl
      have t1 := hq₁.2.2.2.2.2.2.1; have t2 := hq₂.2.2.2.2.2.2.1
      show (SH c₁ i₁).t / W = (SH c₂ i₂).t / W
      rw [Int.ediv_eq_zero_of_lt t1 (by omega), Int.ediv_eq_zero_of_lt t2 (by omega)]
    rcases lt_trichotomy (SH c₁ i₁).q (SH c₂ i₂).q with hlt | heq | hgt
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₁ i₁).q + 1 ≤ (SH c₂ i₂).q by omega) hso
      rw [add_mul, one_mul] at this
      omega
    · exact heq
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₂ i₂).q + 1 ≤ (SH c₁ i₁).q by omega) hso
      rw [add_mul, one_mul] at this
      omega
  -- same window
  have hrr : (SH c₁ i₁).r = (SH c₂ i₂).r := by rw [hqq] at a₁ b₁; omega
  have htt : (SH c₁ i₁).t = (SH c₂ i₂).t := by
    have e1 := hq₁.2.2.1; have e2 := hq₂.2.2.1
    have hW1 : (SH c₁ i₁).W = (SH c₂ i₂).W := rfl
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
end Sol.F32Q
