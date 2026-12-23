import Sol.F32S3LPaths
import Sol.F32S3Eval
import Sol.F32SSound

/-! # Per-thread soundness for the fp32 three-input kernel with all inputs strided, symbolic shapes

A copy of `F32S3Sound.lean` with separate value functions for full windows (`vt`) and the tail (`bt`).

The strided one-input proof (`F32SSound.lean`) with two more strided inputs. Shapes are `F32.Sh` with the
output in every pointer field; each input's pointer, row stride and element step are launch constants
(`F32S3Eval.lean`). Only the output must be aligned. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32S3L
open Sol.F32S3
open N IntEval
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts ptrFacts mkDec mkDec_sound checkRun
  of_checkRun shape t_eq cell32)
open Sol.F32S (PreS Sh.AS envIS strFacts stepLe inRows_of)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {bt vt : SymTerm → SymTerm → SymTerm → SymTerm}

def pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
def addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
/-- A term that uses every parameter as an integer (marks them as integer parameters). -/
def paramSum : SymTerm :=
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w64) (addB (pv 24 .w64) (addB (pv 32 .w32)
    (addB (pv 36 .w32) (addB (pv 40 .w32) (addB (pv 44 .w32) (addB (pv 48 .w32) (addB (pv 52 .w32)
    (addB (pv 56 .w32) (addB (pv 60 .w32) (addB (pv 64 .w32) (addB (pv 68 .w32) (pv 72 .w32))))))))))))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32S3Launch (L : Launch 𝕜) (G : ℕ) (a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  pc : MemRead.load L.param 16 .w64 = some (.int d)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p7 : MemRead.load L.param 44 .w32 = some (.int p44)
  psa : MemRead.load L.param 48 .w32 = some (.int sa)
  psb : MemRead.load L.param 52 .w32 = some (.int sb)
  psc : MemRead.load L.param 56 .w32 = some (.int sd)
  pso : MemRead.load L.param 60 .w32 = some (.int so)
  pssa : MemRead.load L.param 64 .w32 = some (.int ssa)
  pssb : MemRead.load L.param 68 .w32 = some (.int ssb)
  pssc : MemRead.load L.param 72 .w32 = some (.int ssd)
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
  sc0 : 0 ≤ sd
  so0 : 0 ≤ so
  ssa0 : 0 ≤ ssa
  ssb0 : 0 ≤ ssb
  ssc0 : 0 ≤ ssd
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  sc1 : sd < 2 ^ 31
  so1 : so < 2 ^ 31
  ssa1 : ssa < 2 ^ 31
  ssb1 : ssb < 2 ^ 31
  ssc1 : ssd < 2 ^ 31
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ d
  o0 : 0 ≤ o
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qc : (T / W) * sd < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 64 < 2 ^ 62
  cEnd : d + 4 * ((T / W) * sd) + 4 * ((4 * W) * ssd) + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 4 * ((4 * W) * ssa) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 4 * ((4 * W) * ssb) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b
  sepC : d + 4 * ((T / W) * sd) + 4 * ((4 * W) * ssd) + 12 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ d

section
variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}


theorem cta_lt (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envI3_sound (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envI3 (shape o o o n W T so so so c i) a sa ssa b sb ssb d sd ssd v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
  have hc := cta_lt hL c
  intro v z h
  unfold envI3 at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shape] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pa | exact hL.pb | exact hL.pc | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.psa | exact hL.psb | exact hL.psc | exact hL.pso | exact hL.pssa | exact hL.pssb | exact hL.pssc)


theorem preT (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (shape o o o n W T so so so c i) := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shape], by simp [shape]; omega, by simp [shape], ?_, hL.T0, hL.T1, hL.W1, hL.W2⟩
  simp only [Sh.t, shape]; omega

theorem preW (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape o o o n W T so so so c i).t < T) : PreW (shape o o o n W T so so so c i) := by
  have hT := preT hL c i
  set s := shape o o o n W T so so so c i with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qo; have := hL.oEnd
  exact ⟨hT, ht, hL.n0, hL.n1, hL.so0, hL.so0, hL.so0, hL.so4, hL.so4, hL.so4, hL.o0, hL.o0, hL.o0,
    hL.o16, hL.o16, hL.o16, hL.so1, hL.so1, hL.so1, (by show s.q * so < 2 ^ 31; omega),
    (by show s.q * so < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩

theorem preS3 (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape o o o n W T so so so c i).t < T) : PreS3 (shape o o o n W T so so so c i) a sa ssa b sb ssb d sd ssd := by
  have hT := preT hL c i
  set s := shape o o o n W T so so so c i with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have ma := Int.mul_le_mul_of_nonneg_right hqle hL.sa0
  have mb := Int.mul_le_mul_of_nonneg_right hqle hL.sb0
  have md := Int.mul_le_mul_of_nonneg_right hqle hL.sc0
  have := hL.qa; have := hL.aEnd; have := hL.qb; have := hL.bEnd; have := hL.qc; have := hL.cEnd
  exact ⟨⟨hL.a0, hL.sa0, hL.sa1, hL.ssa0, hL.ssa1, (by show s.q * sa < 2 ^ 31; omega),
    (by show a + 4 * (s.q * sa) + 4 * ((4 * W) * ssa) + 64 < 2 ^ 62; omega)⟩,
    ⟨hL.b0, hL.sb0, hL.sb1, hL.ssb0, hL.ssb1, (by show s.q * sb < 2 ^ 31; omega),
    (by show b + 4 * (s.q * sb) + 4 * ((4 * W) * ssb) + 64 < 2 ^ 62; omega)⟩,
    ⟨hL.c0, hL.sc0, hL.sc1, hL.ssc0, hL.ssc1, (by show s.q * sd < 2 ^ 31; omega),
    (by show d + 4 * (s.q * sd) + 4 * ((4 * W) * ssd) + 64 < 2 ^ 62; omega)⟩⟩

theorem regMap (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 36) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envI3 (shape o o o n W T so so so c i) a sa ssa b sb ssb d sd ssd) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envI3_sound hL c i) (fun a w z h => by simp [envI3] at h) x h

end

/-! ## Path records -/

theorem chk_tail (hP : PathsOk bd bt vt) (m : Nat) (hm : m ≤ 3) :
    checkRun (runWith bd (tailTbl m)) ((tailW bt).take m) (tailR.take (3 * m)) [] [] = true := by
  interval_cases m
  · exact hP.tail0
  · exact hP.tail1
  · exact hP.tail2
  · exact hP.tail3


def vecVals (tt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [tt (cell32 n64) (cell32 n78) (cell32 n92), tt (cell32 n66) (cell32 n80) (cell32 n94),
    tt (cell32 n67) (cell32 n81) (cell32 n95), tt (cell32 n68) (cell32 n82) (cell32 n96)]
def tailVals (tt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [tt (cell32 n64) (cell32 n78) (cell32 n92), tt (cell32 n118) (cell32 n121) (cell32 n124),
    tt (cell32 n128) (cell32 n131) (cell32 n134), tt (cell32 n138) (cell32 n141) (cell32 n144)]

theorem vecW_mem {s : Sh} (h : PreW s) {a sa ssa b sb ssb d sd ssd : ℤ} {sw : SymGlobalWrite} (hm : sw ∈ vecW vt) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
      sw.addr.eval (envI3 s a sa ssa b sb ssb d sd ssd) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals vt).getD j n10 := by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, 0, by norm_num, by rw [e51 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 1, by norm_num, by rw [e52 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 2, by norm_num, by rw [e53 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 3, by norm_num, by rw [e54 h]; ring_nf, rfl⟩

theorem tailW_mem {s : Sh} (h : PreW s) {a sa ssa b sb ssb d sd ssd : ℤ} {m : Nat} {sw : SymGlobalWrite} (hm : sw ∈ (tailW bt).take m) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < m ∧ j < 4 ∧
      sw.addr.eval (envI3 s a sa ssa b sb ssb d sd ssd) = some (s.P + 16 * s.r + 4 * (j : ℤ)) ∧ sw.val = (tailVals bt).getD j n10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have hj7 : j < 4 := by simp [tailW] at hj; omega
  have hjm : j < m := by simp at hj; omega
  refine ⟨?_, ?_, j, hjm, hj7, ?_⟩
  all_goals interval_cases j
  all_goals first
    | rfl
    | (refine ⟨?_, rfl⟩; simp only [tailW, List.getElem_cons_succ, List.getElem_cons_zero]
       first
        | (rw [e47 h]; ring_nf) | (rw [e115 h]; ring_nf) | (rw [e125 h]; ring_nf) | (rw [e135 h]; ring_nf))

/-! ## Reads stay in the inputs -/

/-- A read lies in the thread's row of one of the inputs. -/
def InRows (s : Sh) (a sa ssa b sb ssb d sd ssd : ℤ) (x : ℤ) (w : Width) : Prop :=
  F32S.InRows s a sa ssa x w ∨ F32S.InRows s b sb ssb x w ∨ F32S.InRows s d sd ssd x w

theorem vecR_mem {s : Sh} (h : PreW s) {a sa ssa b sb ssb d sd ssd : ℤ} (hs : PreS3 s a sa ssa b sb ssb d sd ssd)
    {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI3 s a sa ssa b sb ssb d sd ssd) = some x ∧
      InRows s a sa ssa b sb ssb d sd ssd x rd.width := by
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e64 h hs, Or.inl (by simpa using inRows_of h hs.1 (j := 0) (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e66 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e67 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e68 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e78 h hs, Or.inr (Or.inl (by simpa using inRows_of h hs.2.1 (j := 0) (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e80 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e81 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e82 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e92 h hs, Or.inr (Or.inr (by simpa using inRows_of h hs.2.2 (j := 0) (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e94 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e95 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e96 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩

theorem tailR_mem {s : Sh} (h : PreW s) {a sa ssa b sb ssb d sd ssd : ℤ} (hs : PreS3 s a sa ssa b sb ssb d sd ssd) {m : Nat}
    {rd : SymGlobalRead} (hm : rd ∈ tailR.take m) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI3 s a sa ssa b sb ssb d sd ssd) = some x ∧
      InRows s a sa ssa b sb ssb d sd ssd x rd.width := by
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e64 h hs, Or.inl (by simpa using inRows_of h hs.1 (j := 0) (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e78 h hs, Or.inr (Or.inl (by simpa using inRows_of h hs.2.1 (j := 0) (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e92 h hs, Or.inr (Or.inr (by simpa using inRows_of h hs.2.2 (j := 0) (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e118 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e121 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e124 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e128 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e131 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e134 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e138 h hs, Or.inl (inRows_of h hs.1 (by norm_num) (by norm_num))⟩
  · exact ⟨rfl, _, e141 h hs, Or.inr (Or.inl (inRows_of h hs.2.1 (by norm_num) (by norm_num)))⟩
  · exact ⟨rfl, _, e144 h hs, Or.inr (Or.inr (inRows_of h hs.2.2 (by norm_num) (by norm_num)))⟩

/-! ## Each thread's path -/

def tailLen (s : Sh) : Nat := (s.n - 4 * s.r).toNat

def thTbl (s : Sh) : List (SymTerm × Bool) :=
  if s.T ≤ s.t then exitTbl else if 4 * s.r + 4 ≤ s.n then vecTbl else tailTbl (tailLen s)

def thW (bt vt : SymTerm → SymTerm → SymTerm → SymTerm) (s : Sh) : List SymGlobalWrite :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecW vt else (tailW bt).take (tailLen s)

def thR (s : Sh) : List SymGlobalRead :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecR else tailR.take (3 * tailLen s)

def thB (s : Sh) : List SymStvBase :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecB else []

theorem tailLen_le {s : Sh} (h : PreT s) (hn : ¬ 4 * s.r + 4 ≤ s.n) : tailLen s ≤ 3 := by
  unfold tailLen; omega

theorem thRun (hP : PathsOk bd bt vt) {s : Sh} (h : PreT s) :
    checkRun (runWith bd (thTbl s)) (thW bt vt s) (thR s) (thB s) [] = true := by
  unfold thTbl thW thR thB
  split_ifs with h1 h2
  · exact hP.exit
  · exact hP.vec
  · exact chk_tail hP _ (tailLen_le h h2)

def thRes (bd : Stmt) (s : Sh) : PureExecResult := (runWith bd (thTbl s)).getD ⟨{}, [], [], [], [], false⟩

theorem thRes_spec (hP : PathsOk bd bt vt) {s : Sh} (h : PreT s) :
    runWith bd (thTbl s) = some (thRes bd s) ∧ (thRes bd s).writes = thW bt vt s ∧ (thRes bd s).reads = thR s ∧
      (thRes bd s).stvBases = thB s ∧ (thRes bd s).iteGuards = [] := by
  obtain ⟨x, hx, hw, hr, hb, hg⟩ := of_checkRun (thRun hP h)
  unfold thRes; rw [hx]; exact ⟨rfl, hw, hr, hb, hg⟩

section
variable {L : Launch 𝕜} {G : ℕ} {a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

theorem thTbl_sound (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (shape o o o n W T so so so c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 hT a sa ssa b sb ssb d sd ssd)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL c i (by have hTT : (shape o o o n W T so so so c i).T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW a sa ssa b sb ssb d sd ssd)]; simp; omega
  · have hW := preW hL c i (by have hTT : (shape o o o n W T so so so c i).T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW a sa ssa b sb ssb d sd ssd)]; simp; omega
    · have hm : tailLen (shape o o o n W T so so so c i) ≤ j ↔ (shape o o o n W T so so so c i).n ≤ 4 * (shape o o o n W T so so so c i).r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ c i (e98 hW a sa ssa b sb ssb d sd ssd)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e103 hW a sa ssa b sb ssb d sd ssd)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e108 hW a sa ssa b sb ssb d sd ssd)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e114 hW a sa ssa b sb ssb d sd ssd)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)


/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW bt vt (shape o o o n W T so so so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (shape o o o n W T so so so c i).t < T ∧
    ((4 * (shape o o o n W T so so so c i).r + 4 ≤ n ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
        (x : ℤ) = (shape o o o n W T so so so c i).P + 16 * (shape o o o n W T so so so c i).r + 4 * j ∧
        sw.val = (vecVals vt).getD j n10) ∨
     (n < 4 * (shape o o o n W T so so so c i).r + 4 ∧ sw.width = .w32 ∧ ∃ j : ℕ,
        j < tailLen (shape o o o n W T so so so c i) ∧ j < 4 ∧
        (x : ℤ) = (shape o o o n W T so so so c i).P + 16 * (shape o o o n W T so so so c i).r + 4 * j ∧
        sw.val = (tailVals bt).getD j n10)) := by
  have hTT : (shape o o o n W T so so so c i).T = T := rfl
  have hnn : (shape o o o n W T so so so c i).n = n := rfl
  unfold thW at hsw
  split_ifs at hsw with h1 h2
  · cases hsw
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, ha, hv⟩ := vecW_mem (a := a) (sa := sa) (ssa := ssa) (b := b) (sb := sb) (ssb := ssb) (d := d) (sd := sd) (ssd := ssd) hW hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inl ⟨by omega, hw, j, hj, hx.symm, hv⟩⟩
  · have hW := preW hL c i (by omega)
    obtain ⟨_, hw, j, hj, hj7, ha, hv⟩ := tailW_mem (a := a) (sa := sa) (ssa := ssa) (b := b) (sb := sb) (ssb := ssb) (d := d) (sd := sd) (ssd := ssd) hW hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ c i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inr ⟨by omega, hw, j, hj, hj7, hx.symm, hv⟩⟩


local notation "SH" c:max i:max => (shape o o o n W T so so so c i)

/-- Bytes of a thread's write: inside its row's first `n` elements, inside its window. -/
theorem write_range (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW bt vt (shape o o o n W T so so so c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).t < T ∧ o + 4 * ((SH c i).q * so) + 16 * (SH c i).r ≤ x ∧ (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).q * so) + 16 * (SH c i).r + 16 ∧
      (x : ℤ) + sw.width.bytes ≤ o + 4 * ((SH c i).q * so) + 4 * n ∧ sw.width.bytes ≤ 4 := by
  obtain ⟨ht, hc⟩ := write_loc hL M₀ c i hsw hrun
  have hP : (SH c i).P = o + 4 * ((SH c i).q * so) := rfl
  have hWW : (SH c i).W = W := rfl
  have hnn : (SH c i).n = n := rfl
  have hW := preW hL c i ht
  have hr := rFacts hW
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
theorem write_overlap (hL : F32S3Launch L G a b d o n W T p44 sa sb sd so ssa ssb ssd) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW bt vt (shape o o o n W T so so so c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW bt vt (shape o o o n W T so so so c₂ i₂)) {x₂ : ℕ}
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
end Sol.F32S3L
