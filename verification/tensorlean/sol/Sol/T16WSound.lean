import Sol.T16WPaths
import Sol.T16WEval
import Sol.F32Sound

/-! # Per-thread soundness for the bf16 and fp16 `where` kernels, symbolic shapes

The fp32 `where` proof (`F32WSound.lean`) with the 16-bit three-input kernel's layout
(`T16Sound.lean`): windows of 8 elements, the full window's four 32-bit writes and the tail's 16-bit
writes. A thread's shape `S : ShW` gives the 16-bit three-input shape `S.xy`; the condition's addresses
are `T16WEval.lean`'s. Every statement holds for both kernels' bodies. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol.T16W
open N IntEval
open Sol.T16 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A Sh.B Sh.C PreT PreW qW rFacts ptrFacts ptrFactsC)
open Sol.F32 (mkDec mkDec_sound checkRun of_checkRun t_eq)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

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

/-- The launch: parameter values and preconditions. Shapes are variables. The condition `c` has one byte
per element and row stride `sc` in bytes; the inputs `x` and `y` and the output `o` have 16-bit elements
and row strides `sx`, `sy`, `so` in elements. -/
structure T16WLaunch (L : Launch 𝕜) (G : ℕ) (c x y o n W T p44 sc sx sy so : ℤ) : Prop where
  ntid : L.ntid = some block
  nctaid : L.nctaid = ⟨G, 1, 1⟩
  cluster : L.cluster = ⟨1, 1, 1⟩
  pc : MemRead.load L.param 0 .w64 = some (.int c)
  px : MemRead.load L.param 8 .w64 = some (.int x)
  py : MemRead.load L.param 16 .w64 = some (.int y)
  po : MemRead.load L.param 24 .w64 = some (.int o)
  pn : MemRead.load L.param 32 .w32 = some (.int n)
  pW : MemRead.load L.param 36 .w32 = some (.int W)
  pT : MemRead.load L.param 40 .w32 = some (.int T)
  p6 : MemRead.load L.param 44 .w32 = some (.int p44)
  psc : MemRead.load L.param 48 .w32 = some (.int sc)
  psx : MemRead.load L.param 52 .w32 = some (.int sx)
  psy : MemRead.load L.param 56 .w32 = some (.int sy)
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
  sc0 : 0 ≤ sc
  sx0 : 0 ≤ sx
  sy0 : 0 ≤ sy
  so0 : 0 ≤ so
  sc1 : sc < 2 ^ 31
  sx1 : sx < 2 ^ 31
  sy1 : sy < 2 ^ 31
  so1 : so < 2 ^ 31
  sc8 : sc % 8 = 0
  sx8 : sx % 8 = 0
  sy8 : sy % 8 = 0
  so8 : so % 8 = 0
  c0 : 0 ≤ c
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  o0 : 0 ≤ o
  c16 : c % 16 = 0
  x16 : x % 16 = 0
  y16 : y % 16 = 0
  o16 : o % 16 = 0
  qc : (T / W) * sc < 2 ^ 31
  qx : (T / W) * sx < 2 ^ 31
  qy : (T / W) * sy < 2 ^ 31
  qo : (T / W) * so < 2 ^ 31
  cEnd : c + (T / W) * sc + 16 * W + 64 < 2 ^ 62
  xEnd : x + 2 * ((T / W) * sx) + 16 * W + 64 < 2 ^ 62
  yEnd : y + 2 * ((T / W) * sy) + 16 * W + 64 < 2 ^ 62
  oEnd : o + 2 * ((T / W) * so) + 16 * W + 64 < 2 ^ 62
  rows : n ≤ so ∨ T ≤ W
  sepC : c + (T / W) * sc + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ c
  sepX : x + 2 * ((T / W) * sx) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ x
  sepY : y + 2 * ((T / W) * sy) + 16 * W + 8 ≤ o ∨ o + 2 * ((T / W) * so) + 16 * W + 8 ≤ y

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

def shapeW (c x y o n W T sc sx sy so : ℤ) (cx i : ℕ) : ShW := ⟨cx, i, c, x, y, o, n, W, T, sc, sx, sy, so⟩

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

theorem cta_lt (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) : cc.val < G := by
  have h1 : L.nctaid.size = G := by rw [hL.nctaid]; simp [Dim3.size]
  have := cc.isLt; omega

theorem envIW_sound (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ v z, envIW (SH cc i) v = some z → gridEnvV L E.ntid cc i v = some (.int z) := by
  have hc := cta_lt hL cc
  intro v z h
  unfold envIW at h
  split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [gridEnvV, threadEnv, shapeW] <;>
       first
        | rfl
        | (simp [Dim3.pos, hL.nctaid, Nat.mod_eq_of_lt hc])
        | assumption
        | exact hL.pc | exact hL.px | exact hL.py | exact hL.po | exact hL.pn | exact hL.pW | exact hL.pT
        | exact hL.psc | exact hL.psx | exact hL.psy | exact hL.pso)

theorem preT (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    PreT (SH cc i).xy := by
  have hc := cta_lt hL cc
  have hi : i.val < 256 := i.isLt
  have := hL.G1
  refine ⟨by simp [shapeW, ShW.xy], by simp [shapeW, ShW.xy]; omega, by simp [shapeW, ShW.xy], ?_, hL.T0, hL.T1,
    hL.W1, hL.W2⟩
  simp only [Sh.t, shapeW, ShW.xy]; omega

/-- What a thread with work needs: the two 16-bit inputs' and the output's facts, and the condition's. -/
def PreWW (S : ShW) : Prop := PreW S.xy ∧ PreC S

theorem preW (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (cc : Fin L.nctaid.size) (i : Fin E.ntid)
    (ht : (SH cc i).xy.t < T) : PreWW (SH cc i) := by
  have hT := preT hL cc i
  set s := (SH cc i).xy with hs
  have hq := qW hT
  have hqle : s.q ≤ T / W := Int.ediv_le_ediv (by have := hL.W1; omega) (by omega)
  have hTW : 0 ≤ T / W := Int.ediv_nonneg hL.T0 (by have := hL.W1; omega)
  have mc := Int.mul_le_mul_of_nonneg_right hqle hL.sc0
  have mx := Int.mul_le_mul_of_nonneg_right hqle hL.sx0
  have my := Int.mul_le_mul_of_nonneg_right hqle hL.sy0
  have mo := Int.mul_le_mul_of_nonneg_right hqle hL.so0
  have := hL.qc; have := hL.qx; have := hL.qy; have := hL.qo; have := hL.cEnd; have := hL.xEnd
  have := hL.yEnd; have := hL.oEnd
  refine ⟨⟨hT, ht, hL.n0, hL.n1, hL.sx0, hL.sx0, hL.sy0, hL.so0, hL.sx8, hL.sx8, hL.sy8, hL.so8,
    hL.x0, hL.x0, hL.y0, hL.o0, hL.x16, hL.x16, hL.y16, hL.o16, hL.sx1, hL.sx1, hL.sy1, hL.so1,
    (by show s.q * sx < 2 ^ 31; omega), (by show s.q * sx < 2 ^ 31; omega),
    (by show s.q * sy < 2 ^ 31; omega), (by show s.q * so < 2 ^ 31; omega),
    (by show x + 2 * (s.q * sx) + 16 * W + 64 < 2 ^ 62; omega),
    (by show x + 2 * (s.q * sx) + 16 * W + 64 < 2 ^ 62; omega),
    (by show y + 2 * (s.q * sy) + 16 * W + 64 < 2 ^ 62; omega),
    (by show o + 2 * (s.q * so) + 16 * W + 64 < 2 ^ 62; omega)⟩,
    ⟨hL.sc0, hL.sc1, (by show s.q * sc < 2 ^ 31; omega), hL.c0, hL.c16, hL.sc8,
    (by show c + s.q * sc + 16 * W + 64 < 2 ^ 62; omega)⟩⟩

theorem regMap (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) : RegMapSound (nzRewrite 36) (gridEnvV L E.ntid cc i) M₀ :=
  regMapSound_nzRewrite (z := W) (by simp only [gridEnvV, threadEnv]; exact hL.pW) hL.W1
    (by have := hL.W2; omega)

/-- Integer value of a node gives its value in the thread's environment. -/
theorem evalV (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) {t : SymTerm} {z : ℤ}
    (h : t.eval (envIW (SH cc i)) = some z) :
    t.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ (envIW_sound hL cc i) (fun a w z h => by simp [envIW] at h) t h

end

/-! ## Path records -/

/-- One of the two kernels' bodies. -/
def IsBody (b : Stmt) : Prop := b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH

theorem chk_tail {b : Stmt} (hb : IsBody b) (m : Nat) (hm : m ≤ 7) :
    checkRun (runWith b (tailTbl m)) (tailW.take m) (tailR.take (3 * m)) [] (tailG.take m) = true := by
  interval_cases m
  · exact chk_tail0 b hb
  · exact chk_tail1 b hb
  · exact chk_tail2 b hb
  · exact chk_tail3 b hb
  · exact chk_tail4 b hb
  · exact chk_tail5 b hb
  · exact chk_tail6 b hb
  · exact chk_tail7 b hb

def vecVals : List SymTerm := [n168, n185, n201, n216]
def tailVals : List SymTerm := [n223, n231, n239, n247, n255, n263, n271, n279]

theorem vecW_mem {S : ShW} (h : PreW S.xy) {sw : SymGlobalWrite} (hm : sw ∈ vecW) :
    sw.guard = .const 1 ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
      sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 4 * (j : ℤ)) ∧ sw.val = vecVals.getD j n10 := by
  simp only [vecW, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, 0, by norm_num, by rw [e77 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 1, by norm_num, by rw [e79 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 2, by norm_num, by rw [e80 h]; ring_nf, rfl⟩
  · exact ⟨rfl, rfl, 3, by norm_num, by rw [e82 h]; ring_nf, rfl⟩

theorem tailW_mem {S : ShW} (h : PreW S.xy) {m : Nat} {sw : SymGlobalWrite} (hm : sw ∈ tailW.take m) :
    sw.guard = .const 1 ∧ sw.width = .w16 ∧ ∃ j : ℕ, j < m ∧ j < 8 ∧
      sw.addr.eval (envIW S) = some (S.xy.P + 16 * S.xy.r + 2 * (j : ℤ)) ∧ sw.val = tailVals.getD j n10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have hj7 : j < 8 := by simp [tailW] at hj; omega
  have hjm : j < m := by simp at hj; omega
  refine ⟨?_, ?_, j, hjm, hj7, ?_⟩
  all_goals interval_cases j
  all_goals first
    | rfl
    | (refine ⟨?_, rfl⟩; simp only [tailW, List.getElem_cons_succ, List.getElem_cons_zero]
       first
        | (rw [e74 h]; ring_nf) | (rw [e129 h]; ring_nf) | (rw [e133 h]; ring_nf) | (rw [e135 h]; ring_nf)
        | (rw [e139 h]; ring_nf) | (rw [e141 h]; ring_nf) | (rw [e145 h]; ring_nf) | (rw [e147 h]; ring_nf))

/-! ## Reads stay in the inputs -/

def InRows (S : ShW) (z : ℤ) (w : Width) : Prop :=
  (S.Cr ≤ z ∧ z + w.bytes ≤ S.Cr + 8 * S.xy.r + 8) ∨ (S.xy.B ≤ z ∧ z + w.bytes ≤ S.xy.B + 16 * S.xy.r + 16) ∨
    (S.xy.C ≤ z ∧ z + w.bytes ≤ S.xy.C + 16 * S.xy.r + 16)

theorem vecR_mem {S : ShW} (h : PreWW S) {rd : SymGlobalRead} (hm : rd ∈ vecR) :
    ∃ z, rd.addr.eval (envIW S) = some z ∧ InRows S z rd.width := by
  have hr := rFacts h.1
  simp only [vecR, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, e52 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e83 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e62 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e84 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e85 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e86 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e71 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e87 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e88 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e89 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩

theorem tailR_mem {S : ShW} (h : PreWW S) {m : Nat} {rd : SymGlobalRead} (hm : rd ∈ tailR.take (3 * m)) :
    ∃ z, rd.addr.eval (envIW S) = some z ∧ InRows S z rd.width := by
  have hr := rFacts h.1
  have hm' : rd ∈ tailR := List.mem_of_mem_take hm
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, e52 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e62 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e71 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e130 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e131 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e132 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e134 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e84 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e87 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e136 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e137 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e138 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e83 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e85 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e88 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e142 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e143 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e144 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e146 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e86 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e89 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e148 h.1 h.2, Or.inl (by simp [Width.bytes]; omega)⟩
  · exact ⟨_, e149 h.1, Or.inr (Or.inl (by simp [Width.bytes]; omega))⟩
  · exact ⟨_, e150 h.1, Or.inr (Or.inr (by simp [Width.bytes]; omega))⟩

/-! ## Each thread's path -/

def tailLen (S : ShW) : Nat := (S.xy.n - 8 * S.xy.r).toNat

def thTbl (S : ShW) : List (SymTerm × Bool) :=
  if S.xy.T ≤ S.xy.t then exitTbl else if 8 * S.xy.r + 8 ≤ S.xy.n then vecTbl else tailTbl (tailLen S)

def thW (S : ShW) : List SymGlobalWrite :=
  if S.xy.T ≤ S.xy.t then [] else if 8 * S.xy.r + 8 ≤ S.xy.n then vecW else tailW.take (tailLen S)

def thR (S : ShW) : List SymGlobalRead :=
  if S.xy.T ≤ S.xy.t then [] else if 8 * S.xy.r + 8 ≤ S.xy.n then vecR else tailR.take (3 * tailLen S)

def thB (S : ShW) : List SymStvBase :=
  if S.xy.T ≤ S.xy.t then [] else if 8 * S.xy.r + 8 ≤ S.xy.n then vecB else []

def thG (S : ShW) : List SymTerm :=
  if S.xy.T ≤ S.xy.t then [] else if 8 * S.xy.r + 8 ≤ S.xy.n then [] else tailG.take (tailLen S)

theorem tailLen_le {S : ShW} (h : PreT S.xy) (hn : ¬ 8 * S.xy.r + 8 ≤ S.xy.n) : tailLen S ≤ 7 := by
  unfold tailLen; omega

theorem thRun {b : Stmt} (hb : IsBody b) {S : ShW} (h : PreT S.xy) :
    checkRun (runWith b (thTbl S)) (thW S) (thR S) (thB S) (thG S) = true := by
  unfold thTbl thW thR thB thG
  split_ifs with h1 h2
  · exact chk_exit b hb
  · exact chk_vec b hb
  · exact chk_tail hb _ (tailLen_le h h2)

def thRes (b : Stmt) (S : ShW) : PureExecResult := (runWith b (thTbl S)).getD ⟨{}, [], [], [], [], false⟩

theorem thRes_spec {b : Stmt} (hb : IsBody b) {S : ShW} (h : PreT S.xy) :
    runWith b (thTbl S) = some (thRes b S) ∧ (thRes b S).writes = thW S ∧ (thRes b S).reads = thR S ∧
      (thRes b S).stvBases = thB S ∧ (thRes b S).iteGuards = thG S := by
  obtain ⟨z, hz, hw, hr, hbb, hg⟩ := of_checkRun (thRun hb h)
  unfold thRes; rw [hz]; exact ⟨rfl, hw, hr, hbb, hg⟩

section
variable {L : Launch 𝕜} {G : ℕ} {c x y o n W T p44 sc sx sy so : ℤ}

local notation "SH" cx:max i:max => (shapeW c x y o n W T sc sx sy so cx i)

theorem thTbl_sound (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) :
    ∀ p ∈ thTbl (SH cc i),
      p.1.evalVal (gridEnvV L E.ntid cc i) M₀ = some (.int (if p.2 then 1 else 0)) := by
  have hT := preT hL cc i
  have e6v := evalV hL M₀ cc i (e6 hT)
  intro p hp
  unfold thTbl at hp
  split_ifs at hp with h1 h2
  · simp only [exitTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; rw [e6v]; simp [h1]
  · have hW := preW hL cc i (by have hTT : (SH cc i).xy.T = T := rfl; omega)
    simp only [vecTbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ cc i (e47 hW.1)]; simp; omega
    · exact evalV hL M₀ cc i (e55 hW.1 hW.2)
    · exact evalV hL M₀ cc i (e65 hW.1)
    · exact evalV hL M₀ cc i (e73 hW.1)
  · have hW := preW hL cc i (by have hTT : (SH cc i).xy.T = T := rfl; omega)
    simp only [tailTbl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · rw [e6v]; simp [h1]
    · rw [evalV hL M₀ cc i (e47 hW.1)]; simp; omega
    · have hm : tailLen (SH cc i) ≤ j ↔ (SH cc i).xy.n ≤ 8 * (SH cc i).xy.r + j := by
        unfold tailLen; omega
      interval_cases j <;> simp only [tailGs, List.getD_cons_succ, List.getD_cons_zero] <;>
      first
        | (rw [evalV hL M₀ cc i (e91 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e96 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e101 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e106 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e111 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e117 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e123 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
        | (rw [evalV hL M₀ cc i (e128 hW.1)]; simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | omega)

/-- Where a thread's write lands, from its path. -/
theorem write_loc (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW (SH cc i)) {z : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid cc i) M₀ z) :
    (SH cc i).xy.t < T ∧
    ((8 * (SH cc i).xy.r + 8 ≤ n ∧ sw.width = .w32 ∧ ∃ j : ℕ, j < 4 ∧
        (z : ℤ) = (SH cc i).xy.P + 16 * (SH cc i).xy.r + 4 * j ∧ sw.val = vecVals.getD j n10) ∨
     (n < 8 * (SH cc i).xy.r + 8 ∧ sw.width = .w16 ∧ ∃ j : ℕ, j < tailLen (SH cc i) ∧ j < 8 ∧
        (z : ℤ) = (SH cc i).xy.P + 16 * (SH cc i).xy.r + 2 * j ∧ sw.val = tailVals.getD j n10)) := by
  have hTT : (SH cc i).xy.T = T := rfl
  have hnn : (SH cc i).xy.n = n := rfl
  unfold thW at hsw
  split_ifs at hsw with h1 h2
  · cases hsw
  · have hW := preW hL cc i (by omega)
    obtain ⟨_, hw, j, hj, ha, hv⟩ := vecW_mem hW.1 hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ cc i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inl ⟨by omega, hw, j, hj, hx.symm, hv⟩⟩
  · have hW := preW hL cc i (by omega)
    obtain ⟨_, hw, j, hj, hj7, ha, hv⟩ := tailW_mem hW.1 hsw
    have hx := hrun.2.1
    rw [evalV hL M₀ cc i ha, Option.some.injEq, Val.int.injEq] at hx
    exact ⟨by omega, Or.inr ⟨by omega, hw, j, hj, hj7, hx.symm, hv⟩⟩

/-- Bytes of a thread's write: inside its row's first `n` elements, inside its window. -/
theorem write_range (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (cc : Fin L.nctaid.size) (i : Fin E.ntid) {sw : SymGlobalWrite}
    (hsw : sw ∈ thW (SH cc i)) {z : ℕ}
    (hrun : sw.RunsAt (gridEnvV L E.ntid cc i) M₀ z) :
    (SH cc i).xy.t < T ∧ o + 2 * ((SH cc i).xy.q * so) + 16 * (SH cc i).xy.r ≤ z ∧
      (z : ℤ) + sw.width.bytes ≤ o + 2 * ((SH cc i).xy.q * so) + 16 * (SH cc i).xy.r + 16 ∧
      (z : ℤ) + sw.width.bytes ≤ o + 2 * ((SH cc i).xy.q * so) + 2 * n ∧ sw.width.bytes ≤ 4 := by
  obtain ⟨ht, hc⟩ := write_loc hL M₀ cc i hsw hrun
  have hP : (SH cc i).xy.P = o + 2 * ((SH cc i).xy.q * so) := rfl
  have hnn : (SH cc i).xy.n = n := rfl
  have hW := preW hL cc i ht
  have hr := rFacts hW.1
  have hq := qW hW.1.toPreT
  rcases hc with ⟨h8, hw, j, hj, hx, _⟩ | ⟨h8, hw, j, hj, hj7, hx, _⟩
  · rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega
  · have : (j : ℤ) < n - 8 * (SH cc i).xy.r := by
      have : (j : ℤ) < (tailLen (SH cc i) : ℤ) := by exact_mod_cast hj
      unfold tailLen at this; omega
    rw [hP] at hx; rw [hw]; simp only [Width.bytes]
    refine ⟨ht, ?_, ?_, ?_, by norm_num⟩ <;> push_cast <;> omega

/-- Two writes that overlap are the same write of the same thread. -/
theorem write_overlap (hL : T16WLaunch L G c x y o n W T p44 sc sx sy so) (M₀ : Mem 𝕜)
    (c₁ : Fin L.nctaid.size) (i₁ : Fin E.ntid) {sw₁ : SymGlobalWrite}
    (h₁ : sw₁ ∈ thW (SH c₁ i₁)) {x₁ : ℕ}
    (hr₁ : sw₁.RunsAt (gridEnvV L E.ntid c₁ i₁) M₀ x₁)
    (c₂ : Fin L.nctaid.size) (i₂ : Fin E.ntid) {sw₂ : SymGlobalWrite}
    (h₂ : sw₂ ∈ thW (SH c₂ i₂)) {x₂ : ℕ}
    (hr₂ : sw₂.RunsAt (gridEnvV L E.ntid c₂ i₂) M₀ x₂)
    (hov : x₁ < x₂ + sw₂.width.bytes ∧ x₂ < x₁ + sw₁.width.bytes) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ sw₁.width = sw₂.width ∧ sw₁.val = sw₂.val := by
  obtain ⟨ht₁, a₁, b₁, e₁, _⟩ := write_range hL M₀ c₁ i₁ h₁ hr₁
  obtain ⟨ht₂, a₂, b₂, e₂, _⟩ := write_range hL M₀ c₂ i₂ h₂ hr₂
  have hq₁ := qW (preT hL c₁ i₁)
  have hq₂ := qW (preT hL c₂ i₂)
  have hso := hL.so0
  have hqq : (SH c₁ i₁).xy.q = (SH c₂ i₂).xy.q := by
    rcases hL.rows with hrows | hTW
    swap
    · have t1 := hq₁.2.2.2.2.2.2.1; have t2 := hq₂.2.2.2.2.2.2.1
      show (SH c₁ i₁).xy.t / W = (SH c₂ i₂).xy.t / W
      rw [Int.ediv_eq_zero_of_lt t1 (by omega), Int.ediv_eq_zero_of_lt t2 (by omega)]
    rcases lt_trichotomy (SH c₁ i₁).xy.q (SH c₂ i₂).xy.q with hlt | heq | hgt
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₁ i₁).xy.q + 1 ≤ (SH c₂ i₂).xy.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
    · exact heq
    · have := Int.mul_le_mul_of_nonneg_right (show (SH c₂ i₂).xy.q + 1 ≤ (SH c₁ i₁).xy.q by omega) hso
      rw [add_mul, one_mul] at this
      omega
  have hrr : (SH c₁ i₁).xy.r = (SH c₂ i₂).xy.r := by rw [hqq] at a₁ b₁; omega
  have htt : (SH c₁ i₁).xy.t = (SH c₂ i₂).xy.t := by
    have e1 := hq₁.2.2.1; have e2 := hq₂.2.2.1
    have hW1 : (SH c₁ i₁).xy.W = (SH c₂ i₂).xy.W := rfl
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
end Sol.T16W
