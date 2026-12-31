import Sol.AddConc
import Sol.PathExec
import Sol.NodeEval
import Sol.NzDiv2
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.Summary

/-!
# What a kernel does on each path, as data that Lean checks

`pathExec` runs a kernel's structured PTX for one path, given the outcome of each branch as a table of
guards (`mkDec`). `checkRun` compares the run's writes, reads, vector-store bases and leftover guards with
recorded ones. A template records them once for all its kernels, with the stored values as functions of the
input elements (`Split`), and `Split.check` is the one Boolean that each kernel's body must pass.
-/

namespace Sol
open Sol.AddConc

def mkDec (tbl : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  (tbl.find? (fun p => teq p.1 g)).map (·.2)

def rEq (x y : SymGlobalRead) : Bool := teq x.guard y.guard && teq x.addr y.addr && decide (x.width = y.width)
def bEq (x y : SymStvBase) : Bool := teq x.addr y.addr && decide (x.width = y.width) && decide (x.len = y.len)

def lEq {α : Type} (e : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => e x y && lEq e xs ys
  | _, _ => false

theorem eq_of_lEq {α : Type} {e : α → α → Bool} (he : ∀ {x y}, e x y = true → x = y) :
    ∀ {xs ys : List α}, lEq e xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [lEq, Bool.and_eq_true] at h
    rw [he h.1, eq_of_lEq he h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lEq] at h

theorem eq_of_rEq {x y : SymGlobalRead} (h : rEq x y = true) : x = y := by
  simp only [rEq, Bool.and_eq_true, decide_eq_true_eq] at h
  cases x; cases y; simp only at h
  rw [eq_of_teq h.1.1, eq_of_teq h.1.2, h.2]

theorem eq_of_bEq {x y : SymStvBase} (h : bEq x y = true) : x = y := by
  simp only [bEq, Bool.and_eq_true, decide_eq_true_eq] at h
  cases x; cases y; simp only at h
  rw [eq_of_teq h.1.1, h.1.2, h.2]

def checkRun (r : Option PureExecResult) (W : List SymGlobalWrite) (R : List SymGlobalRead)
    (B : List SymStvBase) (G : List SymTerm) : Bool :=
  match r with
  | some r => wsEq r.writes W && lEq rEq r.reads R && lEq bEq r.stvBases B && lEq teq r.iteGuards G
  | none => false

theorem of_checkRun {r : Option PureExecResult} {W R B G}
    (h : checkRun r W R B G = true) :
    ∃ x, r = some x ∧ x.writes = W ∧ x.reads = R ∧ x.stvBases = B ∧ x.iteGuards = G := by
  unfold checkRun at h
  split at h
  · rename_i x
    simp only [Bool.and_eq_true] at h
    exact ⟨x, rfl, eq_of_wsEq h.1.1.1, eq_of_lEq eq_of_rEq h.1.1.2, eq_of_lEq eq_of_bEq h.1.2,
      eq_of_lEq eq_of_teq h.2⟩
  · cases h

/-- One path of a thread: its branch decisions, and the writes, reads, vector-store bases and leftover
guards that the executor records for them. Every write has the width `w`. -/
structure Path where
  tbl : List (SymTerm × Bool)
  W : List SymGlobalWrite := []
  R : List SymGlobalRead := []
  B : List SymStvBase := []
  G : List SymTerm := []
  w : Width := .w32

/-- The CTA shape of every kernel here. -/
def block : Dim3 := ⟨256, 1, 1⟩

/-- A launch's parameters: byte offset, width and integer value of each. -/
abbrev Params := List (ℕ × Width × ℤ)

/-- The parameters' offsets and widths, all of them integers. -/
def Params.specs (p : Params) : List ParamSpec := p.map fun x => (x.1, x.2.1, true)

/-- The integers that thread `tid` of CTA `cx` starts from. -/
def Params.env (p : Params) (cx tid : ℤ) : Var → Option ℤ
  | .tid => some tid
  | .sreg .ctaidX => some cx
  | .param off w => (p.find? fun x => decide (x.1 = off ∧ x.2.1 = w)).map (·.2.2)
  | _ => none

/-- The summary shared by all kernels here: 256 threads per CTA, and every parameter used as an integer. -/
def elemSummary (ps : List ParamSpec) : KernelSummary :=
  { ntid := 256, params := ps.map (fun p => (p.1, p.2.1)),
    writes := [{ (default : WriteSummary) with
      guard := ps.foldr (fun p t => .app2 (.ibin .add ⟨.b, .w64⟩) (.var (.param p.1 p.2.1)) t) (.const 0) }] }


/-- The first test of every kernel: thread `256 cta + tid` has no window, because the window count (the
parameter at `off`) is not larger. -/
def noWindow (off : ℕ) : SymTerm :=
  .app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 8))
    (.var .tid)) (.var (.param off .w32))

/-- A kernel that splits each row into windows of `K` elements, one per thread. The parameters at `offW` and
`offT` are the windows per row and in all; the kernel divides by the first without a zero test. A thread
exits when it has no window, takes the path `vec` for a full window, and for the row's last `m < K`
elements `tail.take m`: the first `m` writes of `tail`, whose element `j` is skipped by the guard `gs[j]`. -/
structure Split where
  ps : List ParamSpec
  offW : ℕ
  offT : ℕ
  K : ℕ
  vec : Path
  tail : Path
  gs : List SymTerm
  /-- Reads per tail element. -/
  rds : ℕ := 0
  /-- A second divisor without a zero test: the first outer size, for kernels with two outer dimensions. -/
  offS : ℕ := offW

def Split.rm (k : Split) : SymTerm → SymTerm := nzRewrite2 k.offW k.offS
def Split.exit (k : Split) : Path := { tbl := [(noWindow k.offT, true)] }

/-- The path for a tail of `m` elements. A leftover guard `tail.G[j]` belongs to element `j`. -/
def Split.tailP (k : Split) (m : ℕ) : Path :=
  { k.tail with
    tbl := k.tail.tbl ++ k.gs.mapIdx fun j g => (g, decide (m ≤ j))
    W := k.tail.W.take m, R := k.tail.R.take (k.rds * m), G := k.tail.G.take m }

/-- The path of thread `t` with window `r`, for `T` windows and rows of `n` elements. -/
def Split.path (k : Split) (t r n T : ℤ) : Path :=
  if T ≤ t then k.exit else if k.K * r + k.K ≤ n then k.vec else k.tailP (n - k.K * r).toNat

/-- The executor's run of `body` on path `p` does what `p` records. -/
def Split.runs (k : Split) (body : Stmt) (p : Path) : Bool :=
  checkRun (pathExec block k.ps k.rm (mkDec p.tbl) initPureRegs0 body) p.W p.R p.B p.G

/-- Every path of `body` does what `k` records, and `body` has no cluster-collective or async instruction. -/
def Split.check (k : Split) (body : Stmt) : Bool :=
  paramSpecsCheck (elemSummary k.ps) k.ps && PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync body && k.runs body k.exit && k.runs body k.vec &&
    (List.range k.K).all fun m => k.runs body (k.tailP m)

theorem Split.runs_path {k : Split} {body : Stmt} (h : k.check body = true) (hK : 0 < k.K) {t r n T : ℤ} :
    k.runs body (k.path t r n T) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  unfold path
  split_ifs
  exacts [h.1.1.2, h.1.2, h.2 _ (by omega)]

end Sol
