import Sol.RowSumExec
import Sol.RedProbe
import Sol.WarpEnv

/-!
# The row sum on one fixed launch: the per-thread runs

The launch (`pval`, `ceL`), the register rewrite `rmR` (fold every term with one value for all 256
threads to that constant), the branch decisions `decC` for the two lane classes, the shuffle stages
`stages` recorded from one run, and `check`, which `Sol.RowSumCheckT`/`Sol.RowSumCheckF` have the
kernel decide. Soundness of each piece is in `Sol.RowSumTheorem`.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.RowSum

def body : Stmt := Sol.RedProbe.body
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := Sol.RedProbe.ps

/-- The launch's integer parameters by offset and width: x at byte 4096, out at 65536, 8 rows,
row stride 256, output stride 1, row length 256. -/
def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096
  | 8, .w64 => some 65536
  | 16, .w32 => some 8
  | 20, .w32 => some 256
  | 24, .w32 => some 1
  | 28, .w32 => some 256
  | _, _ => none

/-- The launch's integer parameters and CTA index (one CTA). -/
def ceL : Var → Option ℤ
  | .param off w => pval off w
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 0
  | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1
  | .sreg .nctaidY => some 1
  | .sreg .nctaidZ => some 1
  | _ => none

def ceT (t : Nat) : Var → Option ℤ
  | .tid => some t
  | v => ceL v

/-- Every thread index below 256, with a few first so a term that differs between threads is
rejected after a few evaluations. -/
def lanes : List Nat := [1, 31, 32, 255] ++ List.range 256

theorem mem_lanes {i : Nat} (hi : i < 256) : i ∈ lanes :=
  List.mem_append_right _ (List.mem_range.mpr hi)

/-- A term with the same integer value for every thread index below 256 becomes that constant. -/
def uniConst (t : SymTerm) : SymTerm :=
  match t with
  | .const _ => t
  | _ => match t.eval (ceT 0) with
    | some z => if lanes.all (fun i => t.eval (ceT i) == some z) then .const z else t
    | none => t

def rmR (t : SymTerm) : SymTerm := uniConst (Sol.concTerm ceL t)

def decOf (t : Nat) (g : SymTerm) : Option Bool :=
  match g.eval (ceT t) with
  | some 1 => some true
  | some 0 => some false
  | _ => none

/-- The recording run: like `pathExecD`, but every unguarded shuffle is accepted and its source
term recorded. -/
def recRun (dec : SymTerm → Option Bool) (pr : PureRegs) : Stmt → Option (PureExecResult × List (Nat × Nat × SymTerm))
  | .skip => (pureExecStmtD { packD := true } block ps pr .skip).map (·, [])
  | .instr gi =>
    match gi.instr, gi.guard with
    | .shfl _ d none a (.imm k) _ _, none =>
      some (⟨Sol.mapRegs rmR (pr.set B32 d.idx (.var (.warpValue gi.site 0 0))), [], [], [], [], false⟩,
        [(gi.site, k.toNat, pr.opnd a)])
    | _, _ => (pureExecStmtD { packD := true } block ps pr (.instr gi)).map fun r =>
        ({ r with regs := Sol.mapRegs rmR r.regs }, [])
  | .seq s₁ s₂ => do
    let (o₁, l₁) ← recRun dec pr s₁
    let (o₂, l₂) ← recRun dec o₁.regs s₂
    some (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩, l₁ ++ l₂)
  | .ite c s₁ s₂ =>
    match dec (pr.guard c) with
    | some true => recRun dec pr s₁
    | some false => recRun dec pr s₂
    | none => (pureExecStmtD { packD := true } block ps pr (.ite c s₁ s₂)).map (·, [])
  | .doWhile b c => do
    let (o, l) ← recRun dec pr b
    match dec (o.regs.guard c) with
    | some false => some (o, l)
    | _ => none

/-- A guard's value for every thread of a lane class: lanes with `tid % 32 = 0` (`true`) or the
rest (`false`). `some b` only when every thread of the class gives the same 0/1 value. -/
def inCls (cls : Bool) (j : Nat) : Bool := (j % 32 == 0) == cls

def decC (cls : Bool) (g : SymTerm) : Option Bool :=
  let rep := if cls then 0 else 1
  match decOf rep g with
  | some b =>
    if lanes.all (fun j => !inCls cls j || g.eval (ceT j) == g.eval (ceT rep)) then some b
    else none
  | none => none

def stages : List (Nat × Nat × SymTerm) :=
  ((recRun (decOf 0) initPureRegs0 body).map (·.2)).getD []

def D : ExecCfg := { packD := true, shfls := stages.map fun st => (st.1, st.2.2) }

def run (cls : Bool) : Option PureExecResult := Sol.pathExecD D block ps rmR (decC cls) initPureRegs0 body

/-! ## Checks on the two runs, decided by the kernel in `Sol.RowSumCheck` -/

def emptyRes : PureExecResult := ⟨{}, [], [], [], [], false⟩

def res (cls : Bool) : PureExecResult := (run cls).getD emptyRes

def outBase : Nat := 65536

/-- A read of a thread of the class is disabled, or lies at least 8 bytes below the output. -/
def readOkC (cls : Bool) (r : PtxSem.Symbolic.Reconstruct.StmtCert.SymGlobalRead) : Bool :=
  (List.range 256).all fun j => !inCls cls j ||
    match r.guard.eval (ceT j) with
    | some 1 => (match r.addr.eval (ceT j) with
        | some a => decide (0 ≤ a ∧ a + r.width.bytes + 8 ≤ (outBase : ℤ))
        | none => false)
    | some _ => true
    | none => false

/-- The store of lane 0 of warp `w` is enabled and writes 4 bytes at `out + 4 w`. -/
def writeOk (w : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  decide (w.width = .w32) && (List.range 256).all fun j => !inCls true j ||
    (w.guard.eval (ceT j) == some 1 && w.addr.eval (ceT j) == some ((outBase + 4 * (j / 32) : Nat) : ℤ))

def check (cls : Bool) : Bool :=
  match run cls with
  | some r => r.stvBases.isEmpty && r.iteGuards.isEmpty && r.reads.all (readOkC cls) &&
      (if cls then r.writes.length == 1 && r.writes.all writeOk else r.writes.isEmpty)
  | none => false

end Sol.RowSum
