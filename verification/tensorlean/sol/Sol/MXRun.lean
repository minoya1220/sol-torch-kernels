import Sol.PathExecL
import Sol.MXProbe
import Sol.WarpEnv2
import Sol.LetVars

/-!
# The 128-lane row variance and mean (`var_mean`) on one fixed launch: the per-thread runs

`Sol.VarRun` for the `var_mean` kernel: each lane keeps a four-value state (Welford's count, mean
and sum of squared deviations, and a plain sum for the mean), so each butterfly shuffles four values
and lane 0 of each warp stores four values in four shared buffers. Lane 0 of each team writes two
outputs: the variance at byte 65536 and the mean at byte 69632, each with stride 1.

The launch (`pval`, `ceL`: one CTA of 256 threads, 2 rows of 1024 fp32 values at byte 4096, row
stride 1024, the row length 1024.0 and the correction 1.0), the register rewrite `rmR`, branch
decisions for the three lane classes (`tid % 128 = 0`, other `tid % 32 = 0`, the rest), the exchange
steps `stgs` recorded from one run, the executor settings per class, and `check`, which the kernel
decides in `Sol.MXCheck*`.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.WarpEnv2

namespace Sol.MX

def body : Stmt := Sol.MXProbe.body
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := Sol.MXProbe.ps

def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096
  | 8, .w64 => some 65536
  | 16, .w64 => some 69632
  | 24, .w32 => some 2
  | 28, .w32 => some 1024
  | 32, .w32 => some 1
  | 36, .w32 => some 1
  | 40, .w32 => some 1024
  | 44, .w32 => some 1
  | _, _ => none

/-- The site of the lane-0 broadcast of the shared base. -/
def bcastSite : Nat := 8

/-- The launch's integer parameters, the CTA index (one CTA), and the broadcast shared base (0). -/
def ceL : Var → Option ℤ
  | .param off w => pval off w
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 0
  | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1
  | .sreg .nctaidY => some 1
  | .sreg .nctaidZ => some 1
  | .warpValue 8 0 0 => some 0
  | _ => none

def ceT (t : Nat) : Var → Option ℤ
  | .tid => some t
  | v => ceL v

def lanes : List Nat := [1, 31, 32, 127, 128, 255] ++ List.range 256

theorem mem_lanes {i : Nat} (hi : i < 256) : i ∈ lanes :=
  List.mem_append_right _ (List.mem_range.mpr hi)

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

/-- The lane classes: 0 for `tid % 128 = 0` (stores to shared memory and writes the output), 1 for
the other `tid % 32 = 0` (stores to shared memory), 2 for the rest. -/
def cls (j : Nat) : Nat := if j % 128 = 0 then 0 else if j % 32 = 0 then 1 else 2

def rep : Nat → Nat
  | 0 => 0
  | 1 => 32
  | _ => 1

def decC (k : Nat) (g : SymTerm) : Option Bool :=
  match decOf (rep k) g with
  | some b =>
    if lanes.all (fun j => cls j != k || g.eval (ceT j) == g.eval (ceT (rep k))) then some b else none
  | none => none

/-! ## The exchange steps -/

def storer (t : Nat) : Bool := t % 32 == 0
def allLanes (_ : Nat) : Bool := true
def bflySrc (k : Nat) (t : Nat) : Nat := t / 32 * 32 + (t % 32 ^^^ k)
def idxSrc (t : Nat) : Nat := t / 32 * 32

/-- The lane that stores (address term `As`) the shared cell lane `t` loads (address term `Al`). -/
def storers : List Nat := (List.range 256).filter storer

def wrOf (As Al : SymTerm) (t : Nat) : Nat :=
  (storers.find? fun w => As.eval (ceT w) == Al.eval (ceT t)).getD t

/-- What one run records: the exchange steps, and every shared store's address and value. -/
structure Rec where
  stgs : List Stg
  st : List (SymTerm × SymTerm)

/-- The store whose cell lane `0` loads (address term `Al`): its address for some storer is lane
`0`'s load address. -/
def stOf (sts : List (SymTerm × SymTerm)) (Al : SymTerm) : Option (SymTerm × SymTerm) :=
  sts.find? fun (As, _) => storers.any fun w => As.eval (ceT w) == Al.eval (ceT 0)

/-- The named values among the steps: each `selp` result that depends on data is named by a variable
(`Sol.letRep`), so the running maximum's terms stay small. -/
def letsOf (st : List Stg) : List (SymTerm × Var) :=
  st.filterMap fun | .own v@(.warpValue _ 4 _) _ T => some (T, v) | _ => none

/-- How many values site `s` has named so far. -/
def letCount (s : Nat) (st : List Stg) : Nat :=
  (st.filter fun | .own (.warpValue s' 4 _) _ _ => s' == s | _ => false).length

/-- Repeats a loop body `f` until the exit guard `g` is decided false, at most `n` times. -/
def recLoop (f : PureRegs → Rec → Option (PureRegs × Rec)) (g : PureRegs → Option Bool) :
    Nat → PureRegs → Rec → Option (PureRegs × Rec)
  | 0, _, _ => none
  | n + 1, pr, rc => do
    let (p, r) ← f pr rc
    match g p with
    | some false => some (p, r)
    | some true => recLoop f g n p r
    | none => none

/-- The recording run along lane `0`'s decisions. -/
def recRun (pr : PureRegs) (rc : Rec) : Stmt → Option (PureRegs × Rec)
  | .skip => some (pr, rc)
  | .instr gi =>
    match gi.instr, gi.guard with
    | .shfl .bfly d none a (.imm k) _ _, none =>
      some (Sol.mapRegs rmR (pr.set B32 d.idx (.var (.warpValue gi.site 0 0))),
        { rc with stgs := rc.stgs ++ [.own (.warpValue gi.site 1 0) allLanes (pr.opnd a),
          .pull (.warpValue gi.site 0 0) (bflySrc k.toNat) (pr.opnd a)] })
    | .shfl .idx d none a _ _ _, none =>
      some (Sol.mapRegs rmR (pr.set B32 d.idx (.var (.warpValue gi.site 0 0))),
        { rc with stgs := rc.stgs ++ [.own (.warpValue gi.site 1 0) allLanes (pr.opnd a),
          .pull (.warpValue gi.site 0 0) idxSrc (pr.opnd a)] })
    | .st .shared _ .w32 a v, none =>
      some (pr, { stgs := rc.stgs ++ [.own (.warpValue gi.site 3 1) storer (pr.addr a),
          .own (.warpValue gi.site 3 0) storer (pr.opnd v)], st := rc.st ++ [(pr.addr a, pr.opnd v)] })
    | .ld .shared _ .w32 d a, none =>
      match stOf rc.st (pr.addr a) with
      | some (As, V) =>
        some (Sol.mapRegs rmR (pr.set B32 d.idx (.var (.warpValue gi.site 2 0))),
          { rc with stgs := rc.stgs ++ [.own (.warpValue gi.site 2 1) allLanes (pr.addr a),
            .pull (.warpValue gi.site 2 0) (wrOf As (pr.addr a)) V] })
      | none => none
    | .selp t d _ _ _, none =>
      match pureExecStmtD { packD := true } block ps pr (.instr gi) with
      | some r =>
        let p := Sol.mapRegs rmR r.regs
        let T := p.get (.bits t.width) d.idx
        if PtxSem.Symbolic.Reconstruct.StepVal.isTotalInt (fun _ => true) T then some (p, rc) else
        match (letsOf rc.stgs).find? (fun q => symTermEq q.1 T) with
        | some (_, v) => some (p.set (.bits t.width) d.idx (.var v), rc)
        | none =>
          let v := Var.warpValue gi.site 4 (letCount gi.site rc.stgs)
          some (p.set (.bits t.width) d.idx (.var v), { rc with stgs := rc.stgs ++ [.own v allLanes T] })
      | none => none
    | _, _ => (pureExecStmtD { packD := true } block ps pr (.instr gi)).map fun r =>
        (Sol.mapRegs rmR r.regs, rc)
  | .seq s₁ s₂ => do
    let (p₁, r₁) ← recRun pr rc s₁
    recRun p₁ r₁ s₂
  | .ite c s₁ s₂ =>
    match decOf 0 (pr.guard c) with
    | some true => recRun pr rc s₁
    | some false => recRun pr rc s₂
    | none => none
  | .doWhile b c => recLoop (fun p r => recRun p r b) (fun p => decOf 0 (p.guard c)) 4 pr rc

def stgs : List Stg := ((recRun initPureRegs0 ⟨[], []⟩ body).map (·.2.stgs)).getD []

def findOwn (v : Var) : List Stg → Option ((Nat → Bool) × SymTerm)
  | [] => none
  | .own v' act T :: rest => if v' = v then some (act, T) else findOwn v rest
  | _ :: rest => findOwn v rest

def findPull (v : Var) : List Stg → Option ((Nat → Nat) × SymTerm)
  | [] => none
  | .pull v' src T :: rest => if v' = v then some (src, T) else findPull v rest
  | _ :: rest => findPull v rest

def shflsOf (st : List Stg) : List (Nat × SymTerm) :=
  st.filterMap fun | .own (.warpValue s 1 0) _ T => some (s, T) | _ => none

def ldshOf (st : List Stg) : List (Nat × SymTerm) :=
  st.filterMap fun | .own (.warpValue s 2 1) _ A => some (s, A) | _ => none

def stshOf (st : List Stg) : List (Nat × SymTerm × SymTerm) :=
  st.filterMap fun
    | .own (.warpValue s 3 1) _ A => (findOwn (.warpValue s 3 0) st).map fun p => (s, A, p.2)
    | _ => none

/-- The executor settings of a lane class: the shuffles and the shared load for every lane, the
shared store only for the classes that store. -/
def DC (k : Nat) : ExecCfg :=
  { packD := true, shfls := shflsOf stgs, ldsh := ldshOf stgs,
    stsh := if k = 2 then [] else stshOf stgs }

/-- The register rewrite of the checked runs: `rmR`, then the recorded names. -/
def rmL (t : SymTerm) : SymTerm := Sol.letRep (letsOf stgs) (rmR t)

def run (k : Nat) : Option PureExecResult := Sol.pathExecL 4 (DC k) block ps rmL (decC k) initPureRegs0 body

def emptyRes : PureExecResult := ⟨{}, [], [], [], [], false⟩

def res (k : Nat) : PureExecResult := (run k).getD emptyRes

def outBase : Nat := 65536

/-- The index output (int64). -/
def outBase2 : Nat := 69632

def inCls (k j : Nat) : Bool := cls j == k

def readOkC (k : Nat) (r : PtxSem.Symbolic.Reconstruct.StmtCert.SymGlobalRead) : Bool :=
  (List.range 256).all fun j => !inCls k j ||
    match r.guard.eval (ceT j) with
    | some 1 => (match r.addr.eval (ceT j) with
        | some a => decide (0 ≤ a ∧ a + r.width.bytes + 8 ≤ (outBase : ℤ))
        | none => false)
    | some _ => true
    | none => false

/-- The store of lane 0 of team `j / 128` is enabled and writes one `ww`-wide cell at
`base + ww.bytes (j / 128)`. -/
def writeOk (base : Nat) (ww : Width) (w : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  decide (w.width = ww) && (List.range 256).all fun j => !inCls 0 j ||
    (w.guard.eval (ceT j) == some 1 && w.addr.eval (ceT j) == some ((base + ww.bytes * (j / 128) : Nat) : ℤ))

def check (k : Nat) : Bool :=
  match run k with
  | some r => r.stvBases.isEmpty && r.iteGuards.isEmpty && r.reads.all (readOkC k) &&
      (if k = 0 then (match r.writes with
        | [w₁, w₂] => writeOk outBase .w32 w₁ && writeOk outBase2 .w64 w₂
        | _ => false) else r.writes.isEmpty)
  | none => false

end Sol.MX
