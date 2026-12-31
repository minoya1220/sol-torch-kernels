import Sol.F32Paths
import Sol.F32Eval
import Sol.GridCore

/-! # Per-thread soundness for symbolic shapes -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.F32
open N Sol.AddConc IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : SymTerm → SymTerm → SymTerm}

def E : KernelSummary := elemSummary ps

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure F32Launch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pa : MemRead.load L.param 0 .w64 = some (.int a)
  pb : MemRead.load L.param 8 .w64 = some (.int b)
  po : MemRead.load L.param 16 .w64 = some (.int o)
  pn : MemRead.load L.param 24 .w32 = some (.int n)
  pW : MemRead.load L.param 28 .w32 = some (.int W)
  pT : MemRead.load L.param 32 .w32 = some (.int T)
  p6 : MemRead.load L.param 36 .w32 = some (.int p36)
  psa : MemRead.load L.param 40 .w32 = some (.int sa)
  psb : MemRead.load L.param 44 .w32 = some (.int sb)
  pso : MemRead.load L.param 48 .w32 = some (.int so)
  G1 : 256 * G ≤ 2 ^ 31
  T0 : 0 ≤ T
  T1 : T < 2 ^ 31
  W1 : 1 ≤ W
  W2 : 8 * W < 2 ^ 31
  n0 : 0 ≤ n
  n1 : n < 2 ^ 31
  p360 : 0 ≤ p36
  p361 : p36 < 2 ^ 32
  sa0 : 0 ≤ sa
  sb0 : 0 ≤ sb
  so0 : 0 ≤ so
  sa1 : sa < 2 ^ 31
  sb1 : sb < 2 ^ 31
  so1 : so < 2 ^ 31
  sa4 : sa % 4 = 0
  sb4 : sb % 4 = 0
  so4 : so % 4 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  a16 : a % 16 = 0
  b16 : b % 16 = 0
  o16 : o % 16 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 4 * ((T / W) * sa) + 16 * W + 64 < 2 ^ 62
  bEnd : b + 4 * ((T / W) * sb) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 4 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 4 * ((T / W) * sa) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ a
  sepB : b + 4 * ((T / W) * sb) + 16 * W + 8 ≤ o ∨ o + 4 * ((T / W) * so) + 16 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

def shape (a b o n W T sa sb so : ℤ) (c i : ℕ) : Sh := ⟨c, i, a, b, o, n, W, T, sa, sb, so⟩

theorem cta_lt (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envI_sound (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envI (shape a b o n W T sa sb so c i) v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
  have hc := cta_lt hL c
  intro v z h
  unfold envI at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shape] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pa | exact hL.pb | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.psa | exact hL.psb | exact hL.pso)


theorem preT (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (shape a b o n W T sa sb so c i) := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shape], by simp [shape]; omega, by simp [shape], ?_, hL.T0, hL.T1, hL.W1, hL.W2⟩
  simp only [Sh.t, shape]; omega

theorem preW (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape a b o n W T sa sb so c i).t < T) : PreW (shape a b o n W T sa sb so c i) := by
  have hT := preT hL c i
  set s := shape a b o n W T sa sb so c i with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have ma := Int.mul_le_mul_of_nonneg_right hqle hL.sa0
  have mb := Int.mul_le_mul_of_nonneg_right hqle hL.sb0
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qa; have := hL.qb; have := hL.qo; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  exact ⟨hT, ht, hL.n0, hL.n1, hL.sa0, hL.sb0, hL.so0, hL.sa4, hL.sb4, hL.so4, hL.a0, hL.b0, hL.o0,
    hL.a16, hL.b16, hL.o16, hL.sa1, hL.sb1, hL.so1, (by show s.q * sa < 2 ^ 31; omega),
    (by show s.q * sb < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    (by show a + 4 * (s.q * sa) + 16 * W + 64 < 2 ^ 62; omega),
    (by show b + 4 * (s.q * sb) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 4 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩

theorem regMap (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 28) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envI (shape a b o n W T sa sb so c i)) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envI_sound hL c i) (fun a w z h => by simp [envI] at h) x h

end

/-! ## Path records -/

theorem chk_tail (hP : PathsOk bd ut) (m : Nat) (hm : m ≤ 3) :
    checkRun (runWith bd (tailTbl m)) ((tailW ut).take m) (tailR.take (2 * m)) [] [] = true := by
  interval_cases m
  · exact hP.tail0
  · exact hP.tail1
  · exact hP.tail2
  · exact hP.tail3

def cell32 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w32) x
def lo64 (x : SymTerm) : SymTerm := .app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)
def hi64 (x : SymTerm) : SymTerm := .app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)

def vecVals (ut : SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (lo64 n52) (lo64 n61), ut (hi64 n52) (hi64 n61), ut (lo64 n71) (lo64 n72), ut (hi64 n71) (hi64 n72)]
def tailVals (ut : SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (cell32 n52) (cell32 n61), ut (cell32 n92) (cell32 n93), ut (cell32 n71) (cell32 n72),
    ut (cell32 n96) (cell32 n97)]

theorem vecW_run {s : Sh} (h : PreW s) : IsRun (envI s) (vecW ut) (s.P + 16 * s.r) .w32 (vecVals ut) := by
  is_run [e67 h, e68 h, e69 h, e70 h]

theorem tailW_run {s : Sh} (h : PreW s) : IsRun (envI s) (tailW ut) (s.P + 16 * s.r) .w32 (tailVals ut) := by
  is_run [e64 h, e91 h, e94 h, e95 h]

/-! ## Reads stay in the inputs -/

def InRows (s : Sh) (x : ℤ) (w : Width) : Prop :=
  (s.A ≤ x ∧ x + w.bytes ≤ s.A + 16 * s.r + 16) ∨ (s.B ≤ x ∧ x + w.bytes ≤ s.B + 16 * s.r + 16)

theorem vecR_mem {s : Sh} (h : PreW s) {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI s) = some x ∧ InRows s x rd.width := by
  have hr := rFacts h
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e52 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e71 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e61 h, Or.inr (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e72 h, Or.inr (by simp [Width.bytes]; omega)⟩

theorem tailR_mem {s : Sh} (h : PreW s) {m : Nat} {rd : SymGlobalRead} (hm : rd ∈ tailR.take (2 * m)) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI s) = some x ∧ InRows s x rd.width := by
  have hr := rFacts h
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e52 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e61 h, Or.inr (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e92 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e93 h, Or.inr (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e71 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e72 h, Or.inr (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e96 h, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨rfl, _, e97 h, Or.inr (by simp [Width.bytes]; omega)⟩

/-! ## Each thread's path -/

def tailLen (s : Sh) : Nat := (s.n - 4 * s.r).toNat

def thTbl (s : Sh) : List (SymTerm × Bool) :=
  if s.T ≤ s.t then exitTbl else if 4 * s.r + 4 ≤ s.n then vecTbl else tailTbl (tailLen s)

def thW (ut : SymTerm → SymTerm → SymTerm) (s : Sh) : List SymGlobalWrite :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecW ut else (tailW ut).take (tailLen s)

def thR (s : Sh) : List SymGlobalRead :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecR else tailR.take (2 * tailLen s)

def thB (s : Sh) : List SymStvBase :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecB else []

/-- The values thread `s` stores, in address order from `P + 16 r` on. -/
def thVals (ut : SymTerm → SymTerm → SymTerm) (s : Sh) : List SymTerm :=
  if s.T ≤ s.t then [] else if 4 * s.r + 4 ≤ s.n then vecVals ut else (tailVals ut).take (tailLen s)

theorem tailLen_le {s : Sh} (h : PreT s) (hn : ¬ 4 * s.r + 4 ≤ s.n) : tailLen s ≤ 3 := by
  unfold tailLen; omega

theorem thRun (hP : PathsOk bd ut) {s : Sh} (h : PreT s) :
    checkRun (runWith bd (thTbl s)) (thW ut s) (thR s) (thB s) [] = true := by
  unfold thTbl thW thR thB
  split_ifs with h1 h2
  · exact hP.exit
  · exact hP.vec
  · exact chk_tail hP _ (tailLen_le h h2)

theorem thW_run {s : Sh} (hW : s.t < s.T → PreW s) :
    IsRun (envI s) (thW ut s) (s.P + 16 * s.r) .w32 (thVals ut s) := by
  unfold thW thVals
  split_ifs with h1 h2
  · exact IsRun.nil
  · exact vecW_run (hW (by omega))
  · exact (tailW_run (hW (by omega))).take _

theorem thVals_length {s : Sh} (h : PreT s) :
    ((thVals ut s).length : ℤ) = if s.T ≤ s.t then 0 else if 4 * s.r + 4 ≤ s.n then 4 else max (s.n - 4 * s.r) 0 := by
  unfold thVals
  split_ifs with h1 h2
  · rfl
  · rfl
  · have := tailLen_le h h2
    simp only [List.length_take, tailVals, List.length_cons, List.length_nil]
    unfold tailLen at *; omega

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

theorem thTbl_sound (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (shape a b o n W T sa sb so c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 hT)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL c i (by have hTT : (shape a b o n W T sa sb so c i).T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW)]; simp; omega
    · exact evalV hL M₀ c i (e55 hW)
    · exact evalV hL M₀ c i (e63 hW)
  · have hW := preW hL c i (by have hTT : (shape a b o n W T sa sb so c i).T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e45 hW)]; simp; omega
    · have hm : tailLen (shape a b o n W T sa sb so c i) ≤ j ↔ (shape a b o n W T sa sb so c i).n ≤ 4 * (shape a b o n W T sa sb so c i).r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ c i (e74 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e79 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e84 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e90 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)

end
end Sol.F32
