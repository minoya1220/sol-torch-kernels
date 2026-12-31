import Sol.Tc.GemmRun
import Sol.Tc.PolyEval
import Sol.Tc.CodedTrace
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-! # The GEMM body on a symbolic launch: CTA index and problem shape as symbols

As `Sol.Tc.GemmRun`, but the launch is any grid of full 64x64 tiles with `K = 64 nT`, raster 1 and one
batch: the CTA index `(cx, cy)`, the tile counts `M = 64 (cx + 1 + dm)`, `N = 64 (cy + 1 + dn)` and
the three tensors' 16-byte-aligned base addresses are symbols (`Sol.Tc.Poly`). The register map
`rmG` replaces a term by its polynomial (rebuilt as a term) where every lane gives the same one,
and branch decisions `decAllG` come from the polynomial's constant value. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.Gemm Sol.Tc.Poly
open Sol.Tc.GemmRun hiding KK

/-- The tables of one recording run: shuffle, `ldmatrix`, `mma`, `cp.async`, shared loads and stores. -/
abbrev TablesL := List (Nat × SymTerm) × List ((Nat × Nat) × SymTerm) ×
  List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) ×
  List ((Nat × Nat) × SymTerm × SymTerm × Int) × List (Nat × SymTerm) × List (Nat × SymTerm × SymTerm)
/-- What a place runs (`ginfo`). -/
abbrev InfoL := (Nat × Nat) × List Frame × Option Int × Option Int

/-- What the proofs are given for one K: `nT = K / 64` k-tiles, K, and literals recorded from one run of the
trace. The checks in `GemmChecksG` tie each literal to the trace. -/
class GK where
  nT : Nat
  KK : Int
  /-- A bound on the height of an output's add tree. -/
  nH : Nat
  recLG : TablesL
  /-- The trace's states at steps 0, 200, 400, ... -/
  cksG : List CSt
  /-- The trace's last state. -/
  cEndLG : CSt
  /-- What each place runs (`ginfo`), by stretches of 200. -/
  tabsG : List (List InfoL)
  /-- The places of the `ldmatrix` and of the `mma`. -/
  ldmPosL : List Nat
  mmaPosL : List Nat
  /-- The copy that wrote each row an `ldmatrix` reads, by place index and thread: `64 thread + copy`. -/
  ldTab : List (List Nat)
  /-- The writer of each load element, `16 * thread + store`, at `(32 * t + 4 * load + j)`. -/
  wrT : List Nat
  /-- The copies' and the `ldmatrix` places' keys, and the copies' global sources by tile and offset. -/
  cpaKeyL : List (Nat × Nat)
  ldKeyL : List (Nat × Nat)
  srcLT : List (List (Bool × Nat))
  /-- The blocks' rows by key index and warp. -/
  rowTG : List (List (Nat × Nat × Nat))
  wrT2G : List (List Nat)
  /-- The 16 output writes. -/
  wrLitG : List (SymTerm × SymTerm)

export GK (nT KK nH recLG cksG cEndLG tabsG ldmPosL mmaPosL ldTab wrT cpaKeyL ldKeyL srcLT rowTG wrT2G wrLitG)

/-- The number of steps of the trace. -/
scoped notation "nEnd" => (578 * GK.nT + 964)

variable [GK]

/-- The symbols: 0 `cx`, 1 `cy`, 2 `dm`, 3 `dn`, 4 `pA / 16`, 5 `pB / 16`, 6 `pC / 16`, 7 `cz` (the
batch), 8 `dz` (the batches after it). -/
def Bd (i : Nat) : Nat := if i < 4 ∨ i = 7 ∨ i = 8 then 127 else 2 ^ 36

def mP : Poly := add (atom 0) (add (const 1) (atom 2))
def nP : Poly := add (atom 1) (add (const 1) (atom 3))
def zP : Poly := add (atom 7) (add (const 1) (atom 8))

def pvalG : Nat → Width → Option Poly
  | 0, .w64 => some (scale 16 (atom 4)) | 8, .w32 => some (scale 64 mP) | 12, .w32 => some (const KK)
  | 16, .w32 => some (const 1) | 20, .w32 => some (const KK) | 24, .w32 => some (scale (64 * KK) mP)
  | 32, .w64 => some (scale 16 (atom 5)) | 40, .w32 => some (scale 64 nP) | 44, .w32 => some (const KK)
  | 48, .w32 => some (const 1) | 52, .w32 => some (const KK) | 56, .w32 => some (scale (64 * KK) nP)
  | 64, .w64 => some (scale 16 (atom 6)) | 80, .w32 => some (const 1) | 84, .w32 => some (scale 64 nP)
  | 88, .w32 => some (scale 4096 (mul mP nP)) | 96, .w32 => some (const 1)
  | _, _ => none

/-- Variables other than the thread index. -/
def vmap0 : Var → Option Poly
  | .param off w => pvalG off w
  | .sreg .ctaidX => some (atom 0) | .sreg .ctaidY => some (atom 1) | .sreg .ctaidZ => some (atom 7)
  | .warpValue s 0 0 => if s = shflSite then some (const 0) else none
  | _ => none

def vmapT (t : Nat) : Var → Option Poly
  | .tid => some (const t)
  | v => vmap0 v

def C0 : Ctx := ⟨vmap0, Bd⟩
def CT (t : Nat) : Ctx := ⟨vmapT t, Bd⟩

/-- Each symbol as a term. -/
def atomT : Nat → SymTerm
  | 0 => .var (.sreg .ctaidX)
  | 1 => .var (.sreg .ctaidY)
  | 2 => .app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 6)) (.const 1)) (.var (.sreg .ctaidX))
  | 3 => .app2 (.ibin .sub ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.param 40 .w32)) (.const 6)) (.const 1)) (.var (.sreg .ctaidY))
  | 4 => .app2 (.shr ⟨.u, .w64⟩) (.var (.param 0 .w64)) (.const 4)
  | 5 => .app2 (.shr ⟨.u, .w64⟩) (.var (.param 32 .w64)) (.const 4)
  | 6 => .app2 (.shr ⟨.u, .w64⟩) (.var (.param 64 .w64)) (.const 4)
  | 7 => .var (.sreg .ctaidZ)
  | _ => .var (.sreg .nctaidZ)

def u64 : ITy := ⟨.u, .w64⟩

def monoT (m : Mono) (c : Int) : SymTerm :=
  match m, c with
  | i :: m', 1 => m'.foldl (fun acc i => .app2 (.ibin .mulLo u64) acc (atomT i)) (atomT i)
  | _, _ => m.foldl (fun acc i => .app2 (.ibin .mulLo u64) acc (atomT i)) (.const c)

/-- A polynomial as a term (positive monomials added, negative ones taken away). -/
def toTerm (p : Poly) : SymTerm :=
  match asConst p with
  | some c => .const c
  | none =>
    let step := fun acc (mc : Mono × Int) =>
      if 0 ≤ mc.2 then SymTerm.app2 (.ibin .add u64) acc (monoT mc.1 mc.2)
      else .app2 (.ibin .sub u64) acc (monoT mc.1 (-mc.2))
    match p with
    | (m, c) :: rest => if 0 ≤ c then rest.foldl step (monoT m c) else p.foldl step (.const 0)
    | [] => .const 0

/-- `SymTerm.mk1` builds an application of each half or truncation of `t` as is. -/
def mk1Plain (t : SymTerm) : Bool :=
  symTermEq (SymTerm.mk1 (.lo .b32) t) (.app1 (.lo .b32) t) && symTermEq (SymTerm.mk1 (.hi .b32) t) (.app1 (.hi .b32) t) &&
  symTermEq (SymTerm.mk1 trunc16Fn t) (.app1 trunc16Fn t) && symTermEq (SymTerm.mk1 (.lo .b64) t) (.app1 (.lo .b64) t) &&
  symTermEq (SymTerm.mk1 (.hi .b64) t) (.app1 (.hi .b64) t) && symTermEq (SymTerm.mk1 (.lo .b128) t) (.app1 (.lo .b128) t) &&
  symTermEq (SymTerm.mk1 (.hi .b128) t) (.app1 (.hi .b128) t)

/-- Replace `x` by `p` as a term, if that term's polynomial is `p` again. -/
def rebuild (x : SymTerm) (p : Poly) : SymTerm :=
  match asConst p with
  | some c => .const c
  | none =>
    let t := toTerm p
    if pev C0 t == some p && mk1Plain t then t else x

def uniP (x : SymTerm) : SymTerm :=
  match x with
  | .const _ => x
  | _ => match pev C0 x with
    | some p => rebuild x p
    | none => match pev (CT 0) x with
      | some p => if lanes.all (fun i => pev (CT i) x == some p) then rebuild x p else x
      | none => x

def rmG (t : SymTerm) : SymTerm := uniP t

def decOfG (t : Nat) (g : SymTerm) : Option Bool :=
  match (pev (CT t) g).bind asConst with
  | some 1 => some true
  | some 0 => some false
  | _ => none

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
      pure (nilRes (Sol.mapRegs rmG (pr.set B32 d.idx (.var (.warpValue gi.site 0 0)))))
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
      | some r => pure { r with regs := Sol.mapRegs rmG r.regs }
      | none => fail gi "pure executor"
  | .seq s₁ s₂ => do
    let o₁ ← run pr s₁
    let o₂ ← run o₁.regs s₂
    pure ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match decOfG 0 (pr.guard c) with
    | some true => run pr s₁
    | some false => run pr s₂
    | none => throw s!"ite undecided at {(sitesOf s₁).head?}"
  | .doWhile b c => loopR (fun p => run p b) (fun p => decOfG 0 (p.guard c)) 64 pr

def resG : Except String (PureExecResult × Rec) := (run initPureRegs0 body).run ({} : Rec)

def recG : Rec := match resG with | .ok (_, rc) => rc | .error _ => {}

def decAllG (g : SymTerm) : Option Bool :=
  match decOfG 0 g with
  | some b => if lanes.all (fun j => decOfG j g == some b) then some b else none
  | none => none

def chkG : Option PureExecResult :=
  pathExecT 64 (D recG) recG.T block ps rmG decAllG initPureRegs0 body

end Sol.Tc.GemmRunG

