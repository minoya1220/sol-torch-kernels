import Sol.Cmp16SSPaths
import Sol.Cmp16SSEval
import Sol.PathGrid

/-! # Per-thread soundness for symbolic shapes -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.Cmp16SS
open N Sol.AddConc IntEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/- The kernel's structured body and its value functions. -/
variable {bd : Stmt} {ut : Fn2}

def pv (off : Nat) (w : Width) : SymTerm := .var (.param off w)
def addB (x y : SymTerm) : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) x y
/-- A term that uses every parameter as an integer (marks them as integer parameters). -/
def paramSum : SymTerm :=
  addB (pv 0 .w64) (addB (pv 8 .w64) (addB (pv 16 .w64) (addB (pv 24 .w32) (addB (pv 28 .w32)
    (addB (pv 32 .w32) (addB (pv 36 .w32) (addB (pv 40 .w32) (addB (pv 44 .w32) (addB (pv 48 .w32) (addB (pv 52 .w32) (pv 56 .w32)))))))))))

def E : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with guard := paramSum }] }

theorem hpsE : ParamSpecsValid E ps := paramSpecsValid_of_check (by decide)

/-- The launch: parameter values and preconditions. Shapes are variables. -/
structure Cmp16Launch (L : Launch 𝕜) (G : ℕ) (a b o n W T p36 sa sb so ssa ssb : ℤ) : Prop where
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
  pssa : MemRead.load L.param 52 .w32 = some (.int ssa)
  pssb : MemRead.load L.param 56 .w32 = some (.int ssb)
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
  ssa0 : 0 ≤ ssa
  ssa1 : ssa < 2 ^ 31
  ssb0 : 0 ≤ ssb
  ssb1 : ssb < 2 ^ 31
  so8 : so % 8 = 0
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  o0 : 0 ≤ o
  o8 : o % 8 = 0
  qa : (T / W) * sa < 2 ^ 31
  qb : (T / W) * sb < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  aEnd : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 64 < 2 ^ 62
  bEnd : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 64 < 2 ^ 62
  oEnd : o + (T / W) * so + 8 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepA : a + 2 * ((T / W) * sa) + 2 * ((8 * W) * ssa) + 10 ≤ o ∨ o + (T / W) * so + 8 * W + 8 ≤ a
  sepB : b + 2 * ((T / W) * sb) + 2 * ((8 * W) * ssb) + 10 ≤ o ∨ o + (T / W) * so + 8 * W + 8 ≤ b

section
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

def shape (a b o n W T sa sb so ssa ssb : ℤ) (c i : ℕ) : Sh := ⟨c, i, a, b, o, n, W, T, sa, sb, so, ssa, ssb⟩

theorem cta_lt (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) : c.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := c.isLt; omega

theorem envI_sound (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envI (shape a b o n W T sa sb so ssa ssb c i) v = some z → gridEnvV L E.ntid c i v = some (.int z) := by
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
        | exact hL.psa | exact hL.psb | exact hL.pso | exact hL.pssa | exact hL.pssb)


theorem preT (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (shape a b o n W T sa sb so ssa ssb c i) := by
  have hc := cta_lt hL c
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shape], by simp [shape]; omega, by simp [shape], ?_, hL.T0, hL.T1, hL.W1, hL.W2⟩
  simp only [Sh.t, shape]; omega

theorem preW (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (c : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (shape a b o n W T sa sb so ssa ssb c i).t < T) : PreW (shape a b o n W T sa sb so ssa ssb c i) := by
  have hT := preT hL c i
  set s := shape a b o n W T sa sb so ssa ssb c i with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have ma := Int.mul_le_mul_of_nonneg_right hqle hL.sa0
  have mb := Int.mul_le_mul_of_nonneg_right hqle hL.sb0
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qa; have := hL.qb; have := hL.qo; have := hL.aEnd; have := hL.bEnd; have := hL.oEnd
  exact ⟨hT, ht, hL.n0, hL.n1, hL.sa0, hL.sb0, hL.so0, hL.so8, hL.a0, hL.b0, hL.o0,
    hL.o8, hL.sa1, hL.sb1, hL.so1, (by show s.q * sa < 2 ^ 31; omega),
    (by show s.q * sb < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    hL.ssa0, hL.ssa1, hL.ssb0, hL.ssb1,
    (by show a + 2 * (s.q * sa) + 2 * ((8 * W) * ssa) + 64 < 2 ^ 62; omega),
    (by show b + 2 * (s.q * sb) + 2 * ((8 * W) * ssb) + 64 < 2 ^ 62; omega),
    (by show o + s.q * so + 8 * W + 64 < 2 ^ 62; omega)⟩

theorem regMap (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 28) (gridEnvV L E.ntid c i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {x : SymTerm} {z : ℤ}
    (h : x.eval (envI (shape a b o n W T sa sb so ssa ssb c i)) = some z) :
    x.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envI_sound hL c i) (fun a w z h => by simp [envI] at h) x h

theorem mkDec_sound {tbl : List (SymTerm × Bool)} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (htbl : ∀ p ∈ tbl, p.1.evalVal env M₀ = some (.int (if p.2 then 1 else 0))) :
    ∀ g b, mkDec tbl g = some b → g.evalVal env M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold mkDec at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have he := List.find?_some hp
  rw [← eq_of_teq he]
  exact htbl p hm


end

/-! ## Path records -/

theorem chk_tail (hP : PathsOk bd ut) (m : Nat) (hm : m ≤ 7) :
    checkRun (runWith bd (tailTbl m)) ((tailW ut).take m) (tailR.take (2 * m)) [] [] = true := by
  interval_cases m
  · exact hP.tail0
  · exact hP.tail1
  · exact hP.tail2
  · exact hP.tail3
  · exact hP.tail4
  · exact hP.tail5
  · exact hP.tail6
  · exact hP.tail7

def cell32 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w32) x
def cell16 (x : SymTerm) : SymTerm := .app1 (Fn1.initCell Width.w16) x
def lo32 (x : SymTerm) : SymTerm := .app1 (Fn1.lo PackTy.b32) (.app1 (Fn1.initCell Width.w32) x)
def hi32 (x : SymTerm) : SymTerm := .app1 (Fn1.hi PackTy.b32) (.app1 (Fn1.initCell Width.w32) x)

/-- The vector path's two stored words. -/
def vecVals (c : Fn2) : List SymTerm :=
  [pack4 (selC c (cell16 n61) (cell16 n79)) (selC c (cell16 n63) (cell16 n81))
    (selC c (cell16 n64) (cell16 n82)) (selC c (cell16 n65) (cell16 n83)),
   pack4 (selC c (cell16 n66) (cell16 n84)) (selC c (cell16 n67) (cell16 n85))
    (selC c (cell16 n68) (cell16 n86)) (selC c (cell16 n69) (cell16 n87))]
/-- The tail path's stored bytes. -/
def tailVals (c : Fn2) : List SymTerm :=
  [byteOf (selC c (cell16 n61) (cell16 n79)), byteOf (selC c (cell16 n130) (cell16 n133)), byteOf (selC c (cell16 n137) (cell16 n140)), byteOf (selC c (cell16 n144) (cell16 n147)), byteOf (selC c (cell16 n151) (cell16 n154)), byteOf (selC c (cell16 n158) (cell16 n161)), byteOf (selC c (cell16 n165) (cell16 n168)), byteOf (selC c (cell16 n172) (cell16 n175))]

theorem vecW_mem {s : Sh} (h : PreW s) {sw : SymGlobalWrite} (hm : sw ∈ vecW ut) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 2 ∧
      sw.addr.eval (envI s) = some (s.P + 8 * s.r + 4 * (j : ℤ)) ∧ sw.val = (vecVals ut).getD j n10 := by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl, 0, by norm_num, by rw [e48 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 1, by norm_num, by rw [e50 h]; ring_nf, rfl⟩

theorem tailW_mem {s : Sh} (h : PreW s) {m : Nat} {sw : SymGlobalWrite} (hm : sw ∈ (tailW ut).take m) :
    sw.guard = .const 1 ∧ sw.width = .w8 ∧ ∃ j : ℕ, j < m ∧ j < 8 ∧
      sw.addr.eval (envI s) = some (s.P + 8 * s.r + (j : ℤ)) ∧ sw.val = (tailVals ut).getD j n10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have hj7 : j < 8 := by simp [tailW] at hj; omega
  have hjm : j < m := by simp at hj; omega
  refine ⟨?_, ?_, j, hjm, hj7, ?_⟩
  all_goals interval_cases j
  all_goals first
    | rfl
    | (refine ⟨?_, rfl⟩; simp only [tailW, List.getElem_cons_succ, List.getElem_cons_zero]
       first
        | (rw [e45 h]; ring_nf) | (rw [e127 h]; ring_nf) | (rw [e134 h]; ring_nf) | (rw [e141 h]; ring_nf)
        | (rw [e148 h]; ring_nf) | (rw [e155 h]; ring_nf) | (rw [e162 h]; ring_nf) | (rw [e169 h]; ring_nf))

/-! ## Reads stay in the inputs -/

def InRows (s : Sh) (x : ℤ) (w : Width) : Prop :=
  (s.A ≤ x ∧ x + w.bytes ≤ s.A + 2 * ((8 * s.r + 7) * s.ssa) + 2) ∨
    (s.B ≤ x ∧ x + w.bytes ≤ s.B + 2 * ((8 * s.r + 7) * s.ssb) + 2)

/-- `j ss ≤ (8 r + 7) ss` for the window's elements. -/
theorem winLe {r ss : ℤ} (j : ℤ) (hj0 : 0 ≤ j) (hj : j ≤ 8 * r + 7) (hss : 0 ≤ ss) :
    0 ≤ 2 * (j * ss) ∧ 2 * (j * ss) ≤ 2 * ((8 * r + 7) * ss) :=
  ⟨by have := Int.mul_nonneg hj0 hss; omega, by have := Int.mul_le_mul_of_nonneg_right hj hss; omega⟩

theorem inA {s : Sh} (h : PreW s) (j : ℤ) (hj0 : 0 ≤ j) (hj : j ≤ 8 * s.r + 7) :
    InRows s (s.A + 2 * (j * s.ssa)) .w16 := by
  have := winLe (r := s.r) j hj0 hj h.ssa0; left; simp only [Width.bytes]; omega
theorem inB {s : Sh} (h : PreW s) (j : ℤ) (hj0 : 0 ≤ j) (hj : j ≤ 8 * s.r + 7) :
    InRows s (s.B + 2 * (j * s.ssb)) .w16 := by
  have := winLe (r := s.r) j hj0 hj h.ssb0; right; simp only [Width.bytes]; omega

theorem vecR_mem {s : Sh} (h : PreW s) {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI s) = some x ∧ InRows s x rd.width := by
  have hr := rFacts h
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e61 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e63 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e64 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e65 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e66 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e67 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e68 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e69 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e79 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e81 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e82 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e83 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e84 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e85 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e86 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e87 h, inB h _ (by omega) (by omega)⟩

theorem tailR_mem {s : Sh} (h : PreW s) {m : Nat} {rd : SymGlobalRead} (hm : rd ∈ tailR.take (2 * m)) :
    rd.guard = .const 1 ∧ ∃ x, rd.addr.eval (envI s) = some x ∧ InRows s x rd.width := by
  have hr := rFacts h
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, e61 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e79 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e130 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e133 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e137 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e140 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e144 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e147 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e151 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e154 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e158 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e161 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e165 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e168 h, inB h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e172 h, inA h _ (by omega) (by omega)⟩
  · exact ⟨rfl, _, e175 h, inB h _ (by omega) (by omega)⟩

/-! ## Each thread's path -/

def tailLen (s : Sh) : Nat := (s.n - 8 * s.r).toNat

def thTbl (s : Sh) : List (SymTerm × Bool) :=
  if s.T ≤ s.t then exitTbl else if 8 * s.r + 8 ≤ s.n then vecTbl else tailTbl (tailLen s)

def thW (ut : Fn2) (s : Sh) : List SymGlobalWrite :=
  if s.T ≤ s.t then [] else if 8 * s.r + 8 ≤ s.n then vecW ut else (tailW ut).take (tailLen s)

def thR (s : Sh) : List SymGlobalRead :=
  if s.T ≤ s.t then [] else if 8 * s.r + 8 ≤ s.n then vecR else tailR.take (2 * tailLen s)

def thB (s : Sh) : List SymStvBase :=
  if s.T ≤ s.t then [] else if 8 * s.r + 8 ≤ s.n then vecB else []

theorem tailLen_le {s : Sh} (h : PreT s) (hn : ¬ 8 * s.r + 8 ≤ s.n) : tailLen s ≤ 7 := by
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
variable {L : Launch 𝕜} {G : ℕ} {a b o n W T p36 sa sb so ssa ssb : ℤ}

theorem thTbl_sound (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (shape a b o n W T sa sb so ssa ssb c i),
      p.1.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL c i
  have e6v := evalV hL M₀ c i (e6 hT)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL c i (by have hTT : (shape a b o n W T sa sb so ssa ssb c i).T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e44 hW)]; simp; omega
  · have hW := preW hL c i (by have hTT : (shape a b o n W T sa sb so ssa ssb c i).T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ c i (e44 hW)]; simp; omega
    · have hm : tailLen (shape a b o n W T sa sb so ssa ssb c i) ≤ j ↔ (shape a b o n W T sa sb so ssa ssb c i).n ≤ 8 * (shape a b o n W T sa sb so ssa ssb c i).r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ c i (e89 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e94 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e99 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e104 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e109 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e115 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e121 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ c i (e126 hW)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)


/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (shape a b o n W T sa sb so ssa ssb c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (shape a b o n W T sa sb so ssa ssb c i).t < T ∧
    ((8 * (shape a b o n W T sa sb so ssa ssb c i).r + 8 ≤ n ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 2 ∧
        (x : ℤ) = (shape a b o n W T sa sb so ssa ssb c i).P + 8 * (shape a b o n W T sa sb so ssa ssb c i).r + 4 * j ∧
        sw.val = (vecVals ut).getD j n10) ∨
     (n < 8 * (shape a b o n W T sa sb so ssa ssb c i).r + 8 ∧ sw.width = .w8 ∧ ∃ j : ℕ,
        j < tailLen (shape a b o n W T sa sb so ssa ssb c i) ∧ j < 8 ∧
        (x : ℤ) = (shape a b o n W T sa sb so ssa ssb c i).P + 8 * (shape a b o n W T sa sb so ssa ssb c i).r + j ∧
        sw.val = (tailVals ut).getD j n10)) := by
  have hTT : (shape a b o n W T sa sb so ssa ssb c i).T = T := rfl
  have hnn : (shape a b o n W T sa sb so ssa ssb c i).n = n := rfl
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


local notation "SH" c:max i:max => (shape a b o n W T sa sb so ssa ssb c i)

/-- Bytes of a thread's write: inside its row's first `n` elements, inside its window. -/
theorem write_range (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW ut (shape a b o n W T sa sb so ssa ssb c i)) {x : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid c i) M₀ x) :
    (SH c i).t < T ∧ o + (SH c i).q * so + 8 * (SH c i).r ≤ x ∧ (x : ℤ) + sw.width.bytes ≤ o + (SH c i).q * so + 8 * (SH c i).r + 8 ∧
      (x : ℤ) + sw.width.bytes ≤ o + (SH c i).q * so + n ∧ sw.width.bytes ≤ 4 := by
  obtain ⟨ht, hc⟩ := write_loc hL M₀ c i hsw hrun
  have hP : (SH c i).P = o + (SH c i).q * so := rfl
  have hWW : (SH c i).W = W := rfl
  have hnn : (SH c i).n = n := rfl
  have hW := preW hL c i ht
  have hr := rFacts hW
  have hq := qW hW.toPreT
  rcases hc with ⟨h8, hw, j, hj, hx, _⟩ | ⟨h8, hw, j, hj, hj7, hx, _⟩
  · rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega
  · have : (j : ℤ) < n - 8 * (SH c i).r := by
      have : (j : ℤ) < (tailLen (SH c i) : ℤ) := by exact_mod_cast hj
      unfold tailLen at this; omega
    rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega

theorem t_eq (c₁ c₂ : ℕ) (i₁ i₂ : ℕ) (hi₁ : i₁ < 256) (hi₂ : i₂ < 256)
    (h : (256 * (c₁ : ℤ) + i₁) = 256 * c₂ + i₂) : c₁ = c₂ ∧ i₁ = i₂ := by omega

/-- Two writes that overlap are the same write of the same thread. -/
theorem write_overlap (hL : Cmp16Launch L G a b o n W T p36 sa sb so ssa ssb) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW ut (shape a b o n W T sa sb so ssa ssb c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW ut (shape a b o n W T sa sb so ssa ssb c₂ i₂)) {x₂ : ℕ}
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
end Sol.Cmp16SS
