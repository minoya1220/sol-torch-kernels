import Sol.Tc.GemmRunG
import Sol.Tc.PathExecTS
import Sol.Tc.CodedTrace
import Sol.Tc.PolyEval
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-! # The GEMM body on a symbolic launch with partial edge tiles

As `Sol.Tc.GemmRunG`, but the last tiles may be partial: `M = 64 (cx + dm) + 1 + r` with
`r < 64` (any `M`), and `N = 64 (cy + dn) + 8 + 8 s` with `s < 8` (a multiple of 8, so that each
16-byte copy and store is aligned), `K = 64 nT`, raster 1. The recorder (`run`) runs the whole kernel
on this launch: the copies' source sizes `selp P 16 0` (0 for a row past the matrix) go to `cpaS`,
the prologue's exit test, which rounds `M / 64` and `N / 64` up, is decided by `decAllE`
(`gExitE_eval`), and the epilogue's store branches, which lanes answer differently, are recorded
and left open (`undecG`). -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.Gemm Sol.Tc.Poly
open Sol.Tc.GemmRun hiding KK
open Sol.Tc.GemmRunG (GK InfoL TablesL)

/-- As `TablesL`, with the copies whose size depends on the CTA. -/
abbrev TablesE := List (Nat × SymTerm) × List ((Nat × Nat) × SymTerm) ×
  List ((Nat × Nat) × List SymTerm × List SymTerm × List SymTerm) ×
  List ((Nat × Nat) × SymTerm × SymTerm × Int) × List (Nat × SymTerm) × List (Nat × SymTerm × SymTerm) ×
  List ((Nat × Nat) × SymTerm × SymTerm × SymTerm)

/-- What the proofs for partial edge tiles are given for one K, beyond `GK`: the literals recorded from the shared
trace, and from its 16 tails, one for each choice of the epilogue's four store branches. -/
class GKE where
  recLE : TablesE
  cksE : List CSt
  cEndLE : CSt
  tabsE : List (List InfoL)
  /-- The four store branches' guards. -/
  gsE : List SymTerm
  /-- Each choice's tail length, end state and table. -/
  lensV : List Nat
  cEndsV : List CSt
  tabsV : List (List InfoL)

export GKE (recLE cksE cEndLE tabsE gsE lensV cEndsV tabsV)

/-- The number of steps of the shared trace, up to the epilogue's first store. -/
scoped notation "kE" => (578 * GK.nT + 887)

variable [GK]

/-- The symbols: 0 `cx`, 1 `cy`, 2 `dm`, 3 `dn`, 4 `pA / 16`, 5 `pB / 16`, 6 `pC / 16`, 7 `cz` (the
batch), 8 `dz` (the batches after it), 9 `r` (`M`'s last tile, less one), 10 `s` (`N`'s, in
eights, less one). -/
def Bd (i : Nat) : Nat := if i < 4 ∨ i = 7 ∨ i = 8 then 127 else if i = 9 then 63 else if i = 10 then 7 else 2 ^ 36

/-- `M / 64` rounded down past the partial tile: `M = 64 (cx + dm) + 1 + a9`. -/
def mP : Poly := add (scale 64 (add (atom 0) (atom 2))) (add (const 1) (atom 9))
def nP : Poly := add (scale 64 (add (atom 1) (atom 3))) (add (const 8) (scale 8 (atom 10)))
def zP : Poly := add (atom 7) (add (const 1) (atom 8))

def pvalG : Nat → Width → Option Poly
  | 0, .w64 => some (scale 16 (atom 4)) | 8, .w32 => some mP | 12, .w32 => some (const GK.KK)
  | 16, .w32 => some (const 1) | 20, .w32 => some (const GK.KK) | 24, .w32 => some (scale GK.KK mP)
  | 32, .w64 => some (scale 16 (atom 5)) | 40, .w32 => some nP | 44, .w32 => some (const GK.KK)
  | 48, .w32 => some (const 1) | 52, .w32 => some (const GK.KK) | 56, .w32 => some (scale GK.KK nP)
  | 64, .w64 => some (scale 16 (atom 6)) | 80, .w32 => some (const 1) | 84, .w32 => some nP
  | 88, .w32 => some (mul mP nP) | 96, .w32 => some (const 1)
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

abbrev CpaS := List ((Nat × Nat) × SymTerm × SymTerm × SymTerm)
abbrev ME := StateT (Rec × List SymTerm × CpaS) (Except String)

def failE {α} (gi : GInstr) (msg : String) : ME α :=
  throw s!"site {gi.site} ({tag gi.instr}): {msg}"

def loopR (f : PureRegs → ME PureExecResult) (g : PureRegs → Option Bool) :
    Nat → PureRegs → ME PureExecResult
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

def run (pr : PureRegs) : Stmt → ME PureExecResult
  | .skip => pure (nilRes pr)
  | .instr gi => do
    let (rc, ug, cs) ← get
    match gi.guard, gi.instr with
    | none, .shfl .idx d none a _ _ _ =>
      set ({ rc with shfls := rc.shfls ++ [(gi.site, pr.opnd a)] }, ug, cs)
      pure (nilRes (Sol.mapRegs rmG (pr.set B32 d.idx (.var (.warpValue gi.site 0 0)))))
    | none, .ldmatrix _ ds a => do
      let some n := occOf K pr gi.site | failE gi "occurrence"
      set ({ rc with T := { rc.T with ldm := rc.T.ldm ++ [((gi.site, n), pr.addr a)] } }, ug, cs)
      pure (nilRes (setTcP pr gi.site 4 n ds))
    | none, .mmaSync _ _ d a b c _ => do
      let some n := occOf K pr gi.site | failE gi "occurrence"
      let g := fun (rs : List (Reg B32)) => rs.map fun x => pr.get B32 x.idx
      set ({ rc with T := { rc.T with mma := rc.T.mma ++ [((gi.site, n), g a, g b, g c)] } }, ug, cs)
      pure (nilRes (setTcP pr gi.site 6 n d))
    | none, .cpAsync dA sA _ (some o) => do
      let some n := occOf K pr gi.site | failE gi "occurrence"
      match pr.opnd o with
      | .const z =>
        set ({ rc with T := { rc.T with cpa := rc.T.cpa ++ [((gi.site, n), pr.addr dA, pr.addr sA, z)] } }, ug, cs)
        pure ⟨pr, [], cpaReads (pr.addr sA) z, [⟨pr.addr sA, .w16, z.toNat / 2⟩], [], false⟩
      | .app3 .selp P (.const 16) (.const 0) =>
        set (rc, ug, cs ++ [((gi.site, n), pr.addr dA, pr.addr sA, P)])
        pure ⟨pr, [], cpaReadsP (pr.addr sA) P, [⟨pr.addr sA, .w16, 8⟩], [], false⟩
      | t => failE gi s!"size {repr t}"
    | none, .ldv .shared _ .w32 ds a => do
      set ({ rc with T := { rc.T with ldv := rc.T.ldv ++ [(gi.site, pr.addr a)] } }, ug, cs)
      pure (nilRes (setVarsP pr (ldvVar gi.site) ds))
    | none, .st .shared _ w a v => do
      if w = .w32 then failE gi "st.shared.b32" else
      set ({ rc with T := { rc.T with stw := rc.T.stw ++ [(gi.site, pr.addr a, pr.opnd v)] } }, ug, cs)
      pure (nilRes pr)
    | _, _ =>
      if isNoRegI gi then pure (nilRes pr) else
      if isTcI gi.instr then failE gi "tc form" else
      match pureExecStmtD (D rc) block ps pr (.instr gi) with
      | some r => pure { r with regs := Sol.mapRegs rmG r.regs }
      | none => failE gi "pure executor"
  | .seq s₁ s₂ => do
    let o₁ ← run pr s₁
    let o₂ ← run o₁.regs s₂
    pure ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match decOfG 0 (pr.guard c) with
    | some true => do
      let (rc, ug, cs) ← get
      set ({ rc with log := rc.log ++ [s!"{(sitesOf s₁).head?}/{(sitesOf s₂).head?} T"] }, ug, cs)
      run pr s₁
    | some false => do
      let (rc, ug, cs) ← get
      set ({ rc with log := rc.log ++ [s!"{(sitesOf s₁).head?}/{(sitesOf s₂).head?} F"] }, ug, cs)
      run pr s₂
    | none => do
      let (rc, ug, cs) ← get
      set (rc, ug ++ [pr.guard c], cs)
      if ug.length = 0 then run pr s₂ else run pr s₁
  | .doWhile b c => loopR (fun p => run p b) (fun p => decOfG 0 (p.guard c)) 64 pr

def resG : Except String (PureExecResult × (Rec × List SymTerm × CpaS)) := (run initPureRegs0 body).run (({} : Rec), [], [])

def recG : Rec := match resG with | .ok (_, rc) => rc.1 | .error _ => {}
def undecG : List SymTerm := match resG with | .ok (_, rc) => rc.2.1 | .error _ => []
def cpaSG : CpaS := match resG with | .ok (_, rc) => rc.2.2 | .error _ => []
def decAllG (g : SymTerm) : Option Bool :=
  match decOfG 0 g with
  | some b => if lanes.all (fun j => decOfG j g == some b) then some b else none
  | none => none

def s32E : ITy := ⟨.s, .w32⟩
def b32E : ITy := ⟨.b, .w32⟩

/-- One half of the prologue's exit test: `ceil(X / 64) ≤ c`, `X` the parameter at `off` (a tile
count rounded up) and `c` the CTA index `s`, as the kernel computes it. -/
def gHalf (off : Nat) (s : PtxSem.Semantics.SReg) : SymTerm :=
  .app2 (.setp .le s32E)
    (.app2 (.ibin .add s32E) (.app2 (.shr s32E) (.app2 (.ibin .add s32E) (.var (.param off .w32)) (.const 0)) (.const 6))
      (.app3 .selp (.app2 (.setp .ne b32E) (.var (.param off .w32))
          (.app2 (.ibin .and b32E) (.app2 (.ibin .add s32E) (.var (.param off .w32)) (.const 0)) (.const 4294967232)))
        (.const 1) (.const 0)))
    (.var (.sreg s))

/-- The guard of the prologue's exit branch (a CTA past the tile counts exits): `N`'s test or `M`'s.
The polynomials leave it open, since the tile counts round `M / 64` and `N / 64` up. -/
def gExitE : SymTerm := .app2 (.pbin .or) (gHalf 40 .ctaidY) (gHalf 8 .ctaidX)

/-- Branch decisions: every lane's, or the exit branch's, which no CTA of the launch takes
(`decAllE_sound`). -/
def decAllE (g : SymTerm) : Option Bool :=
  match decAllG g with
  | some b => some b
  | none => if symTermEq g gExitE then some false else none

/-- The recorded tables, with the zero-filled copies. -/
def TS : TcCfgS := { toTcCfg := recG.T, cpaS := cpaSG }

end Sol.Tc.GemmRunE

