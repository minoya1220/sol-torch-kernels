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

theorem launchFits (hL : F32Launch L G a b o n W T p36 sa sb so) : E.LaunchFits block L := by
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have := mul_nonneg hTW hL.sa0; have := mul_nonneg hTW hL.sb0; have := mul_nonneg hTW hL.so0
  obtain ⟨⟩ := hL
  refine elem_launchFits ‹_› rfl ‹_› (by omega) ?_
  simp only [ps, List.forall_mem_cons]
  refine ⟨⟨a, ‹_›, ?_⟩, ⟨b, ‹_›, ?_⟩, ⟨o, ‹_›, ?_⟩, ⟨n, ‹_›, ?_⟩, ⟨W, ‹_›, ?_⟩, ⟨T, ‹_›, ?_⟩, ⟨p36, ‹_›, ?_⟩, ⟨sa, ‹_›, ?_⟩,
    ⟨sb, ‹_›, ?_⟩, ⟨so, ‹_›, ?_⟩, nofun⟩ <;> simp only [Width.bits] <;> omega

/-- Where a working thread's rows and window lie, for the launch-wide bounds. -/
theorem rowFacts (hL : F32Launch L G a b o n W T p36 sa sb so) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape a b o n W T sa sb so c i).t < T) (s : Sh) (hs : s = shape a b o n W T sa sb so c i) :
    s.P = o + 4 * (s.q * so) ∧ s.A = a + 4 * (s.q * sa) ∧ s.B = b + 4 * (s.q * sb) ∧ s.W = W ∧ s.n = n ∧ s.T = T ∧ s.t < T ∧
      0 ≤ s.q * so ∧ s.q * so ≤ T / W * so ∧ 0 ≤ s.q * sa ∧ s.q * sa ≤ T / W * sa ∧ 0 ≤ s.q * sb ∧ s.q * sb ≤ T / W * sb := by
  subst hs
  have hq := qW (preT hL c i)
  have hqle : (shape a b o n W T sa sb so c i).q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ht, Int.mul_nonneg hq.1 hL.so0, Int.mul_le_mul_of_nonneg_right hqle hL.so0,
    Int.mul_nonneg hq.1 hL.sa0, Int.mul_le_mul_of_nonneg_right hqle hL.sa0, Int.mul_nonneg hq.1 hL.sb0,
    Int.mul_le_mul_of_nonneg_right hqle hL.sb0⟩

end

/-! ## Each thread's path -/

def cell32 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w32) x
def lo64 (x : SymTerm) : SymTerm := .app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)
def hi64 (x : SymTerm) : SymTerm := .app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) x)

def vecVals (ut : SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (lo64 n52) (lo64 n61), ut (hi64 n52) (hi64 n61), ut (lo64 n71) (lo64 n72), ut (hi64 n71) (hi64 n72)]
def tailVals (ut : SymTerm → SymTerm → SymTerm) : List SymTerm :=
  [ut (cell32 n52) (cell32 n61), ut (cell32 n92) (cell32 n93), ut (cell32 n71) (cell32 n72),
    ut (cell32 n96) (cell32 n97)]

def exitP : Path := { tbl := exitTbl }
def vecP (ut : SymTerm → SymTerm → SymTerm) : Path :=
  { tbl := vecTbl, W := vecW ut, R := vecR, B := vecB, vals := vecVals ut }
def tailP (ut : SymTerm → SymTerm → SymTerm) (m : ℕ) : Path :=
  { tbl := tailTbl m, W := (tailW ut).take m, R := tailR.take (2 * m), vals := (tailVals ut).take m }

def tailLen (s : Sh) : Nat := (s.n - 4 * s.r).toNat

/-- Thread `s`'s path: it exits when it has no window, else handles a full window or the row's tail. -/
def path (ut : SymTerm → SymTerm → SymTerm) (s : Sh) : Path :=
  if s.T ≤ s.t then exitP else if 4 * s.r + 4 ≤ s.n then vecP ut else tailP ut (tailLen s)

theorem path_run (hP : PathsOk bd ut) {s : Sh} (h : PreT s) :
    checkRun (runWith bd (path ut s).tbl) (path ut s).W (path ut s).R (path ut s).B (path ut s).G = true := by
  unfold path
  split_ifs with h1 h2
  · exact hP.exit
  · exact hP.vec
  · have : tailLen s ≤ 3 := by unfold tailLen; omega
    generalize tailLen s = m at *
    interval_cases m
    exacts [hP.tail0, hP.tail1, hP.tail2, hP.tail3]

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so : ℤ}

theorem path_ok (hL : F32Launch L G a b o n W T p36 sa sb so) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (s : Sh) (hs : s = shape a b o n W T sa sb so c i) :
    (path ut s).Ok (envI s) (gridEnvV L E.ntid c i) M₀ s.t s.P s.r n T o (o + 4 * (T / W * so) + 16 * W) 4 16 .w32 := by
  have hT : PreT s := hs ▸ preT hL c i
  have henv : ∀ v z, envI s v = some z → gridEnvV L E.ntid c i v = some (.int z) := hs ▸ envI_sound hL c i
  have hcell : ∀ a w z, envI s (.initCell a w) = some z → False := fun a w z h => by simp [envI] at h
  have hTT : s.T = T := by rw [hs]; rfl
  unfold path
  split_ifs with h1 h2
  · exact ⟨by unfold exitP exitTbl; path_tbl henv hcell hT, .nil, .inl rfl, nofun, nofun, nofun⟩
  all_goals
    have hW : PreW s := hs ▸ preW hL c i (by rw [← hs]; omega)
    have hf := facts hW
    have hrow := rowFacts hL c i (by rw [← hs]; omega) s hs
    have := hL.sepA; have := hL.sepB
    have e6 := fun h : PreW s => e6 h.toPreT
  · exact ⟨by unfold vecP vecTbl; path_tbl henv hcell hW, by is_run hW 4,
      .inr (by simp only [vecP, vecVals, List.length_cons, List.length_nil, Width.bytes]; omega),
      by unfold vecP vecR; path_reads hW, by unfold vecP vecB; path_reads hW, nofun⟩
  · have hm : (tailLen s : ℤ) = max (s.n - 4 * s.r) 0 := by unfold tailLen; omega
    generalize tailLen s = m at *
    refine ⟨?_, IsRun.take (W := tailW ut) (vals := tailVals ut) (by is_run hW 4) m, ?_,
      fun rd h => ?_, nofun, nofun⟩
    · show ∀ x ∈ [(n6, false), (n45, true), (n74, decide (m ≤ 0)), (n79, decide (m ≤ 1)), (n84, decide (m ≤ 2)),
        (n90, decide (m ≤ 3))], _
      path_tbl henv hcell hW
    · rcases Nat.eq_zero_or_pos m with rfl | h0
      · exact .inl rfl
      · right; simp only [tailP, tailVals, List.length_take, List.length_cons, List.length_nil, Width.bytes]; omega
    · have all : ∀ rd ∈ tailR, ∃ x, rd.addr.eval (envI s) = some x ∧
        (x + rd.width.bytes + 8 ≤ o ∨ o + 4 * (T / W * so) + 16 * W + 8 ≤ x) := by unfold tailR; path_reads hW
      exact all rd (List.mem_of_mem_take h)

end
end Sol.F32
