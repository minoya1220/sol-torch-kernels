import Sol.Tc.GemmBody
import Sol.Tc.PathExecT
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-! # The GEMM body on one fixed launch: a recording run and the proved checker's run

The kernel of `Sol.Tc.Gemm` (PR 28's bf16 GEMM, CTA tile 64x64x64, 3 stages, 128 threads) on one
launch: M = N = 64, K = `KK` (256, so four k-tiles and two trips round the main loop), one batch,
A and B k-major from byte 4096, C after them, one CTA, raster 1. The parameter layout is the
launcher's: three 32-byte tensor structs (pointer at +0, then shape and strides) and the raster.

`res` is a recording run along lane 0's branches: it executes every non-tensor-core instruction
with the fork's executor and records, at each tensor-core site and occurrence (keyed by the loop
counter `%r668` inside the main loop), the terms that `TcCfg` must list, and the epilogue's shared
stores and vector loads. `chk` is `pathExecT` (proved sound, `Sol.Tc.SymTc.pathExecT_sound`) on the
recorded tables, with branch decisions that every lane takes the same way (`decAll`). Evaluated,
`chk` returns a result: the checker accepts the whole body (16 global writes, 256 cp.async read
cells, 36 vector stores). Proving `chk = some _` in the kernel, and the side conditions of
`pathExecT_sound`, is the per-kernel block left to do. -/

namespace Sol.TcKS.GemmRun
open Sol.Tc
open Sol.Tc.Gemm

def block : Dim3 := ⟨128, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w32, true), (12, .w32, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
   (32, .w64, true), (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true), (56, .w32, true),
   (64, .w64, true), (80, .w32, true), (84, .w32, true), (88, .w32, true), (96, .w32, true)]

/-- M = N = 64, K = KK, L = 1, A k-major at 4096 (row stride K), B k-major (row stride K), C row stride N. -/
def KK : Int := 512
def aB : Int := 4096
def bB : Int := aB + 64 * KK * 2
def cB : Int := bB + 64 * KK * 2
def pval : Nat → Width → Option ℤ
  | 0, .w64 => some aB | 8, .w32 => some 64 | 12, .w32 => some KK | 16, .w32 => some 1
  | 20, .w32 => some KK | 24, .w32 => some (64 * KK)
  | 32, .w64 => some bB | 40, .w32 => some 64 | 44, .w32 => some KK | 48, .w32 => some 1
  | 52, .w32 => some KK | 56, .w32 => some (64 * KK)
  | 64, .w64 => some cB | 80, .w32 => some 1 | 84, .w32 => some 64 | 88, .w32 => some 4096
  | 96, .w32 => some 1
  | _, _ => none

def isShfl (i : Instr) : Bool := match i with | .shfl .. => true | _ => false
def shflSite : Nat := ((flat body).find? (fun g => isShfl g.instr)).map (·.site) |>.getD 0

def ceL : Var → Option ℤ
  | .param off w => pval off w
  | .sreg .ctaidX => some 0 | .sreg .ctaidY => some 0 | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1 | .sreg .nctaidY => some 1 | .sreg .nctaidZ => some 1
  | .warpValue s 0 0 => if s = shflSite then some 0 else none
  | _ => none

def ceT (t : Nat) : Var → Option ℤ
  | .tid => some t
  | v => ceL v

def lanes : List Nat := List.range 128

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

def sitesOf : Stmt → List Nat
  | .skip => [] | .instr g => [g.site] | .seq a b => sitesOf a ++ sitesOf b
  | .ite _ a b => sitesOf a ++ sitesOf b | .doWhile b _ => sitesOf b
def loopSites : Stmt → List Nat
  | .seq a b => loopSites a ++ loopSites b | .ite _ a b => loopSites a ++ loopSites b
  | .doWhile b _ => sitesOf b | _ => []
def lsites : List Nat := loopSites body
def K (s : Nat) : Option Nat := if lsites.contains s then some 668 else none

def tag (i : Instr) : String := match i with
  | .ld sp .. => s!"ld {repr sp}" | .ldv sp .. => s!"ldv {repr sp}" | .st sp .. => s!"st {repr sp}"
  | .stv sp .. => s!"stv {repr sp}" | .bar .. => "bar" | .cpAsync .. => "cpAsync"
  | .cpAsyncCommit => "commit" | .cpAsyncWait n => s!"wait {n}" | .shfl .. => "shfl"
  | .ldmatrix .. => "ldmatrix" | .mmaSync .. => "mma" | .bra _ => "bra" | _ => "other"

structure Rec where
  shfls : List (Nat × SymTerm) := []
  T : TcCfg := { K := K, ldm := [], mma := [], cpa := [] }
  log : List String := []
  trips : List PureRegs := []

abbrev M := StateT Rec (Except String)

def fail {α} (gi : GInstr) (msg : String) : M α :=
  throw s!"site {gi.site} ({tag gi.instr}): {msg}"

def D (r : Rec) : ExecCfg := { packD := true, shfls := r.shfls }

def loopR (f : PureRegs → M PureExecResult) (g : PureRegs → Option Bool) :
    Nat → PureRegs → M PureExecResult
  | 0, _ => throw "loop fuel"
  | n + 1, pr => do
    let o ← f pr
    match g o.regs with
    | some false => pure o
    | some true => do
      let o₂ ← loopR f g n o.regs
      pure ⟨o₂.regs, o.writes ++ o₂.writes, o.reads ++ o₂.reads, o.stvBases ++ o₂.stvBases, o.iteGuards ++ o₂.iteGuards, o₂.mayExit⟩
    | none => throw "loop guard undecided"

def nilRes (pr : PureRegs) : PureExecResult := ⟨pr, [], [], [], [], false⟩

def run (pr : PureRegs) : Stmt → M PureExecResult
  | .skip => pure (nilRes pr)
  | .instr gi => do
    let rc ← get
    match gi.guard, gi.instr with
    | none, .shfl .idx d none a _ _ _ =>
      set { rc with shfls := rc.shfls ++ [(gi.site, pr.opnd a)] }
      pure (nilRes (Sol.mapRegs rmR (pr.set B32 d.idx (.var (.warpValue gi.site 0 0)))))
    | none, .ldmatrix _ ds a => do
      let some n := occOf K pr gi.site | fail gi "occurrence"
      set { rc with T := { rc.T with ldm := rc.T.ldm ++ [((gi.site, n), pr.addr a)] } }
      pure (nilRes (setTcP pr gi.site 4 n ds))
    | none, .mmaSync _ _ d a b c _ => do
      let some n := occOf K pr gi.site | fail gi "occurrence"
      let g := fun (rs : List (Reg B32)) => rs.map fun x => pr.get B32 x.idx
      set { rc with T := { rc.T with mma := rc.T.mma ++ [((gi.site, n), g a, g b, g c)] } }
      pure (nilRes (setTcP pr gi.site 6 n d))
    | none, .cpAsync dA sA _ (some o) => do
      let some n := occOf K pr gi.site | fail gi "occurrence"
      let .const z := pr.opnd o | fail gi "size not const"
      set { rc with T := { rc.T with cpa := rc.T.cpa ++ [((gi.site, n), pr.addr dA, pr.addr sA, z)] } }
      pure ⟨pr, [], cpaReads (pr.addr sA) z, [⟨pr.addr sA, .w16, z.toNat / 2⟩], [], false⟩
    | none, .ldv .shared _ .w32 ds a => do
      set { rc with T := { rc.T with ldv := rc.T.ldv ++ [(gi.site, pr.addr a)] } }
      pure (nilRes (setVarsP pr (ldvVar gi.site) ds))
    | none, .st .shared _ w a v => do
      if w = .w32 then fail gi "st.shared.b32" else
      set { rc with T := { rc.T with stw := rc.T.stw ++ [(gi.site, pr.addr a, pr.opnd v)] } }
      pure (nilRes pr)
    | _, _ =>
      if isNoRegI gi then pure (nilRes pr) else
      if isTcI gi.instr then fail gi "tc form" else
      match pureExecStmtD (D rc) block ps pr (.instr gi) with
      | some r => pure { r with regs := Sol.mapRegs rmR r.regs }
      | none => fail gi "pure executor"
  | .seq s₁ s₂ => do
    let o₁ ← run pr s₁
    let o₂ ← run o₁.regs s₂
    pure ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match decOf 0 (pr.guard c) with
    | some true => run pr s₁
    | some false => run pr s₂
    | none => throw s!"ite undecided at {(sitesOf s₁).head?}"
  | .doWhile b c => loopR (fun p => run p b) (fun p => decOf 0 (p.guard c)) 64 pr

def res : Except String (PureExecResult × Rec) := (run initPureRegs0 body).run ({} : Rec)

end Sol.TcKS.GemmRun

namespace Sol.TcKS.GemmRun
open Sol.Tc
open Sol.Tc.SymTc Sol.Tc.Gemm

def rec0 : Rec := match res with | .ok (_, rc) => rc | .error _ => {}

/-- A branch decision taken the same way by every lane. -/
def decAll (g : SymTerm) : Option Bool :=
  match decOf 0 g with
  | some b => if lanes.all (fun j => g.eval (ceT j) == g.eval (ceT 0)) then some b else none
  | none => none

def chk : Option PureExecResult :=
  pathExecT 64 (D rec0) rec0.T block ps rmR decAll initPureRegs0 body

end Sol.TcKS.GemmRun
