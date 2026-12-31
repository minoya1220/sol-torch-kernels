import Sol.Tc.GemmRunE
import Sol.Tc.GemmDefsG
import Sol.Tc.PolyCmp
import Sol.Tc.RowTest

/-! # What the kernel checks of the GEMM's trace with partial edge tiles, as definitions

As `GemmDefsG`, for a launch whose last tiles may be partial (`GKE`): the shared trace has `kE = 578 nT + 887`
steps, up to the epilogue's first store, and each of the 16 choices of the store branches has a tail. -/

set_option maxHeartbeats 0

namespace Sol.Tc.GemmRunE
export Sol.Tc.GemmRun (block ps K lanes shflSite isShfl sitesOf loopSites lsites Rec D)
end Sol.Tc.GemmRunE

variable [Sol.Tc.GemmRunG.GK] [Sol.Tc.GemmRunE.GKE]

namespace Sol.Tc.GemmRunE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRun (K block ps Rec)

def shflsL := recLE.1

def ldmL := recLE.2.1

def mmaL := recLE.2.2.1

def cpaL := recLE.2.2.2.1

def ldvL := recLE.2.2.2.2.1

def stwL := recLE.2.2.2.2.2.1

def cpaSL := recLE.2.2.2.2.2.2

/-- The recorded tables. -/
def TL : TcCfg := { K := K, ldm := ldmL, mma := mmaL, cpa := cpaL, ldv := ldvL, stw := stwL }

/-- The recorded tables, with the zero-filled copies. -/
def TLS : TcCfgS := { toTcCfg := TL, cpaS := cpaSL }

/-- The recorded shuffle table. -/
def DL : ExecCfg := { packD := true, shfls := shflsL }

/-- One instruction of the trace: the proved executor with the recorded tables. -/
def iex (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi)

/-- The trace's start: the body, the initial registers. -/
def s0 : TSt := ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩

/-- `f` steps of the trace from `s` (`none` if it ends sooner). -/
def stepN : Nat → TSt → Option TSt
  | 0, s => some s
  | f + 1, s => match tstep iex decAllE s with
    | some (s', _) => stepN f s'
    | none => none

/-- The coded trace's start: the whole body, the initial registers. -/
def cs0 : CSt := ⟨[.sub []], initPureRegs0, false⟩

/-- The length of a stretch the kernel checks at once. -/
def stretch : Nat := 200

/-- States every `stretch` steps from `s`, `m` of them. -/
def ckFrom : Nat → CSt → List CSt
  | 0, _ => []
  | m + 1, s => s :: ckFrom m ((cstepN Sol.Tc.Gemm.body iex decAllE stretch s).getD s)

/-- The recorded state at step `200 j`. -/
def ck (j : Nat) : CSt := cksE.getD j cs0

/-- A register's term, if it is a constant. -/
def cstOf (t : SymTerm) : Option Int :=
  match t with
  | .const z => some z
  | _ => none

/-- What the invariant needs of a place in the trace: its instruction's site plus one (`0` if the
head is not an instruction) and the instruction's occurrence (by the loop's key register); its
continuation by places; and the constant values, where they are constants, of the loop's key
register `%r668` and of `%r664`, which starts it. -/
def ginfo (c : CSt) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (match c.fr with
    | f :: _ => match f.dec Sol.Tc.Gemm.body with
      | some (.instr gi) => (gi.site + 1, (occOf K c.regs gi.site).getD 0)
      | _ => (0, 0)
    | [] => (0, 0),
   c.fr, cstOf (c.regs.get B32 668), cstOf (c.regs.get B32 664))

/-- The infos of `m` states from `s`. -/
def tabFrom : Nat → CSt → List ((Nat × Nat) × List Frame × Option Int × Option Int)
  | 0, _ => []
  | m + 1, s => ginfo s :: match ctstep Sol.Tc.Gemm.body iex decAllE s with
    | some (s', _) => tabFrom m s'
    | none => []

/-- The table of stretch `j`. -/
def tab (j : Nat) : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabsE.getD j []

end Sol.Tc.GemmRunE

namespace Sol.Tc.GemmRunE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-- The guard of the branch the coded state `c` is at, if it is one. -/
def headG (c : CSt) : Option SymTerm := match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.ite g _ _) => some (c.regs.guard g)
    | _ => none
  | [] => none

/-- Decisions: every lane's (`decAllE`), else the answer `ps` gives the guard. -/
def decL (ps : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  match decAllE g with
  | some x => some x
  | none => (ps.find? fun p => symTermEq g p.1).map (·.2)

/-- From `c`, each branch `decL` leaves open answered by the next of `bs`: the steps taken, the
branches answered, the state where it stops. -/
def runB : Nat → List Bool → List (SymTerm × Bool) → Nat → CSt → Option (Nat × List (SymTerm × Bool) × CSt)
  | 0, _, _, _, _ => none
  | f + 1, bs, ps, n, c => match ctstep Sol.Tc.Gemm.body iex (decL ps) c with
    | some (c', _) => runB f bs ps (n + 1) c'
    | none => match headG c, bs with
      | some g, b :: bs' => if (decL ps g).isNone then runB f bs' (ps ++ [(g, b)]) n c else none
      | _, _ => some (n, ps, c)

/-- Choice `m`'s answers: bit `j` of `m` is the answer to the `j`-th branch (`true`: skip the store). -/
def bv (m : Nat) : List Bool := (List.range 4).map fun j => (m / 2 ^ j) % 2 == 1

/-- Choice `m`'s decisions. -/
def decV (m : Nat) : SymTerm → Option Bool := decL (gsE.zip (bv m))

/-- The infos of `m` states from `s`, under `dec`. -/
def tabFromD (dec : SymTerm → Option Bool) : Nat → CSt → List ((Nat × Nat) × List Frame × Option Int × Option Int)
  | 0, _ => []
  | m + 1, s => ginfo s :: match ctstep Sol.Tc.Gemm.body iex dec s with
    | some (s', _) => tabFromD dec m s'
    | none => []

/-- The number of steps from `c` to where the trace stops, under `dec` (at most `f`). -/
def lenFrom (dec : SymTerm → Option Bool) : Nat → Nat → CSt → Nat
  | 0, n, _ => n
  | f + 1, n, c => match ctstep Sol.Tc.Gemm.body iex dec c with
    | some (c', _) => lenFrom dec f (n + 1) c'
    | none => n

/-- Choice `m`'s tail length. -/
def lenV (m : Nat) : Nat := lensV.getD m 0

/-- Choice `m`'s end state. -/
def cEndV (m : Nat) : CSt := cEndsV.getD m cs0

/-- Choice `m`'s tail table. -/
def tabV (m : Nat) : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabsV.getD m []

/-- Choice `m`'s tail: its table, and an end with nothing left to run. -/
def tailOK (m : Nat) : Bool :=
  stretchTabOK Sol.Tc.Gemm.body iex (decV m) ginfo (lenV m) cEndLE (cEndV m) (tabV m) && (cEndV m).fr.isEmpty

end Sol.Tc.GemmRunE

namespace Sol.Tc.GemmRunE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

/-- The place table of choice `m`'s trace: the shared one before step 3,199, the tail's after. -/
def tabAtV (m k : Nat) : Option ((Nat × Nat) × List Frame × Option Int × Option Int) :=
  if k < kE then (tab (k / 200))[k % 200]? else (tabV m)[k - kE]?

end Sol.Tc.GemmRunE

namespace Sol.Tc.GemmPosE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunE
open Sol.Tc.GemmPosG (Kd kdOf instrAt sitesUnique)
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmRunE

/-- Entry `k` of the trace's table. -/
def tabAt (m k : Nat) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (tabAtV m k).getD ((0, 0), [], none, none)

/-- The kind of instruction place `k` runs (`other` for a structural step). -/
def kdAt (m k : Nat) : Kd :=
  match (tabAt m k).1.1 with
  | 0 => .other
  | s + 1 => match instrAt s with
    | some g => kdOf g.instr
    | none => .other

/-- Place `k`'s continuation, by places in the body. -/
def frAt (m k : Nat) : List Frame := (tabAt m k).2.1

/-- A check of every place of every choice's trace: the shared places once (choice 0's), each
tail's places by choice. -/
def allPlaces (f : Nat → Nat → Bool) : Bool :=
  (List.range kE).all (f 0) && (List.range 16).all fun m => (List.range (lenV m)).all fun j => f m (kE + j)

end Sol.Tc.GemmPosE

namespace Sol.Tc.GemmInvE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
open Sol.Tc.GemmPosG (Kd kdOf instrAt stmtTagIsSeq)
open Sol.Tc.GemmInvG (barsL cmsL waitsL cpaPos epiStart trCollB collsOK ph cm lw keyOf ph7OK lateOK)
open Sol.Tc.Gemm (body flat)

/-- The places check against the kernel-checked table. -/
def placesOK : Bool :=
  (List.range kE).all fun k =>
    let kd := kdAt 0 k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ (578 * nT + 758) ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))

/-- The tails' places: no barrier, commit, copy, wait or shared store; each choice's tail
starts at the shared trace's end. -/
def tailsOK : Bool :=
  (List.range 16).all fun m => (List.range (lenV m)).all fun j =>
    let kd := kdAt m (kE + j)
    !(decide (kd = .bar) || decide (kd = .commit) || decide (kd = .cpa) || decide (kd = .stsh) ||
      decide (kd = .stvsh) || (match kd with | .wait _ => true | _ => false))

end Sol.Tc.GemmInvE

namespace Sol.Tc.GemmThreadE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE
open Sol.Tc.GemmPosG (Kd kdOf instrAt stmtTagIsSeq)
open Sol.Tc.GemmInvG (barsL cmsL waitsL cpaPos epiStart trCollB collsOK ph cm lw keyOf)
open Sol.Tc.Gemm (body flat)

/-- Only place 0 stands for the whole body (checked on the table). -/
def startOK : Bool := allPlaces fun m k => k == 0 || frAt m k != [.sub []]

/-- Place by place: the commits, barriers and waits before it, and where the zero-fill lies. -/
def stepsOK : Bool := allPlaces fun m k =>
  cm (k + 1) == cm k + (if kdAt m k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt m k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt m k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt m k ≠ .stvsh) || decide (k < 312))

/-- A copy to a chunk that an earlier copy wrote comes in a later group, after a wait for the
earlier one's group. -/
def keysOK : Bool := cpaPos.all fun k => cpaPos.all fun q =>
  !(decide (q < k) && keyOf q == keyOf k) || (decide (cm q < cm k) && decide (cm q < lw k))

def coll4 : Instr → Bool
  | .ldmatrix .. | .mmaSync .. | .bar .. | .shfl .. => true
  | _ => false

def instrsOK : Bool := (flat body).all fun gi => gi.guard.isNone && (okI gi.instr || coll4 gi.instr)

/-- Every place before the end has a statement to run (checked on the table). -/
def frOK : Bool := allPlaces fun m k => frAt m k != []

end Sol.Tc.GemmThreadE

namespace Sol.Tc.GemmEpiE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE Sol.Tc.GemmThreadE
open Sol.Tc.GemmPosG (Kd kdOf)
open Sol.Tc.GemmInvG (barsL cmsL waitsL cpaPos epiStart ph cm lw keyOf)
open Sol.Tc.GemmEpiG (stOK)
open Sol.Tc.Gemm (body flat)

/-- The zeroing stores of shared memory all come before place 3013. -/
def stvOK : Bool := allPlaces fun m k => kdAt m k != .stvsh || decide (k < (578 * nT + 701))

end Sol.Tc.GemmEpiE

namespace Sol.Tc.GemmAddrE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunE Sol.Tc.GemmPosE Sol.Tc.GemmInvE
open Sol.Tc.GemmInvG (cpaPos keyOf)
open Sol.Tc.GemmAddrG (chainLt merge msort)
open PtxSem.Symbolic.Reconstruct.TermEquiv Sol.Tc.Poly PtxSem.Symbolic.Reconstruct.PureCert

/-- The checker's record of the copy at place `q`: its shared and global address terms and its row
test (the source size is 16 where the test holds, 0 where the row is past the matrix). -/
def cpaAt (q : Nat) : Option (SymTerm × SymTerm × SymTerm) := cpaSL.lookup ((tabAt 0 q).1.1 - 1, (tabAt 0 q).1.2)

/-- The shared address thread `t`'s copy at place `q` writes. -/
def dstN (t q : Nat) : Nat := match cpaAt q with | some (D, _, _) => ((evalTidOnly t D).getD 0).toNat | none => 0

/-- The global address it reads, as a polynomial in the launch's symbols. -/
def srcP (t q : Nat) : Poly := match cpaAt q with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

/-- Is `q` a row test: a signed 32-bit `<`. -/
def isLt (q : SymTerm) : Bool :=
  match q with
  | .app2 (.setp .lt ⟨.s, .w32⟩) _ _ => true
  | _ => false

/-- The row tests inside `t`, each once (`acc` first). -/
def ltsIn : SymTerm → List SymTerm → List SymTerm
  | .app1 _ a, acc => ltsIn a acc
  | .app2 f a b, acc =>
    let acc' := ltsIn b (ltsIn a acc)
    if isLt (.app2 f a b) && !(acc'.any (symTermEq (.app2 f a b))) then acc' ++ [.app2 f a b] else acc'
  | .app3 _ a b c, acc => ltsIn c (ltsIn b (ltsIn a acc))
  | _, acc => acc

/-- The row tests a copy's size test carries: itself, if it is one, or those it packs. -/
def qsOf (P : SymTerm) : List SymTerm := if isLt P then [P] else ltsIn P []

/-- Which of them it reads back (`predOK`). -/
def jOf (P : SymTerm) : Option Nat := (List.range (qsOf P).length).find? fun j => RowTest.predOK (qsOf P) j P

/-- A row test's comparison: two polynomials within `[0, 2^31)`. -/
def rowCmp (t : Nat) (Q : SymTerm) : Option (Poly × Poly) :=
  match Q with
  | .app2 (.setp .lt ⟨.s, .w32⟩) X Y => cmpOK (CT t) X Y
  | _ => none

/-- The copy's row comparison, for thread `t`. -/
def cpaCmp (t q : Nat) : Option (Poly × Poly) :=
  match cpaAt q with
  | some (_, _, P) => (jOf P).bind fun j => ((qsOf P)[j]?).bind (rowCmp t)
  | none => none

/-- Aligned, and the same chunk for the same stage chunk. -/
def alOK : Bool := (List.range 128).all fun t => (List.range (8 * nT)).all fun i =>
  dstN t (cpaPos.getD i 0) % 16 == 0 && dstN t (cpaPos.getD i 0) == dstN t (cpaPos.getD (i % 24) 0)

/-- A global address term: a polynomial at least `0`, of 16-byte multiples. -/
def srcOKp (t : Nat) (S : SymTerm) : Bool := match pev (CT t) S with
  | some p => decide (0 ≤ (ival Bd p).1) && allDvd 16 p
  | none => false

/-- The recorded copies: a tid-only shared address, a polynomial global address, a size test that
reads back one of the row tests it carries, each a comparison of polynomials. -/
def cpaLOK : Bool := cpaSL.all fun (_, D, S, P) => isTidOnlyIntTerm D && (jOf P).isSome &&
  (List.range 128).all fun t => (match evalTidOnly t D with | some x => decide (0 ≤ x) | none => false) &&
    srcOKp t S && (qsOf P).all fun Q => (rowCmp t Q).isSome

/-- Every copy in the body is of 16 bytes, with a source size. -/
def sizeOK : Bool := (Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => match g.instr with
  | .cpAsync _ _ n ss => n == 16 && ss.isSome | _ => true

/-- The 16-byte chunks of the 128 threads' 24 stage chunks. -/
def slotL : List Nat := (List.range 3072).map fun j => dstN (j / 24) (cpaPos.getD (j % 24) 0) / 16

def slotsOK : Bool := chainLt (msort 13 slotL)

end Sol.Tc.GemmAddrE

namespace Sol.Tc.GemmBridgeE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Symbolic Sol.Tc.GemmRunE Sol.Tc.GemmPosE

def tabChk : Bool := (List.range kE).all fun k => tabAt 0 k == Sol.Tc.GemmPosG.tabAt k

/-- The tails run no instruction of a kind the CTA proof tracks, and no shuffle. -/
def tailChk : Bool := (List.range 16).all fun m => (List.range (lenV m)).all fun j =>
  kdAt m (kE + j) == .other && (tabAt m (kE + j)).1.1 != Sol.Tc.GemmRun.shflSite + 1

end Sol.Tc.GemmBridgeE

namespace Sol.Tc.GemmRunE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly

/-- A guard's two comparisons, `X ≥ Y` each. -/
def gCmp (t : Nat) (g : SymTerm) : Option ((Poly × Poly) × (Poly × Poly)) :=
  match g with
  | .app2 (.pbin .or) (.app2 (.setp .ge ⟨.s, .w32⟩) X1 Y1) (.app2 (.setp .ge ⟨.s, .w32⟩) X2 Y2) =>
    match cmpOK (CT t) X1 Y1, cmpOK (CT t) X2 Y2 with
    | some c1, some c2 => some (c1, c2)
    | _, _ => none
  | _ => none

def gsOK : Bool := gsE.length == 4 && (List.range 128).all fun t => gsE.all fun g => (gCmp t g).isSome

end Sol.Tc.GemmRunE

namespace Sol.Tc.GemmFootE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly

/-- The copies' cells: not constant source terms, each thread's source a polynomial in
`[0, 2^60 - 16)`, each cell the source plus twice its index. -/
def cpaCellOK : Bool := cpaSL.all fun (_, _, S, _) =>
  (match S with | .const _ => false | _ => true) && (List.range 128).all fun t =>
    match pev (CT t) S with
    | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 16 < 2 ^ 60) &&
        (List.range 8).all fun c => c == 0 ||
          pev (CT t) (.app2 (.ibin .add ⟨.b, .w64⟩) S (.const (c * Width.w16.bytes))) == some (add p (const (2 * c)))
    | none => false

/-- A state's global vector store, if it heads one: its ranges within 64 bytes and `[0, 2^60)`. -/
def stvOK1 (s : TSt) : Bool :=
  match s.cont with
  | .instr gi :: _ => match gi.instr with
    | .stv .global .. => match iex s.regs gi with
      | some r => r.stvBases.all fun b => decide (b.len * b.width.bytes ≤ 64) &&
          (List.range 128).all fun t =>
          match pev (CT t) b.addr with
          | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 64 < 2 ^ 60)
          | none => false
      | none => true
    | _ => true
  | _ => true

/-- `stvOK1` at each of the next `n + 1` states from `c`. -/
def walk (dec : SymTerm → Option Bool) : Nat → CSt → Bool
  | 0, c => ((cdecode Sol.Tc.Gemm.body c).map stvOK1).getD true
  | n + 1, c => ((cdecode Sol.Tc.Gemm.body c).map stvOK1).getD true &&
      match ctstep Sol.Tc.Gemm.body iex dec c with
      | some (c', _) => walk dec n c'
      | none => true

/-- Every choice's tail: its global vector stores' ranges. -/
def stvTailOK : Bool := (List.range 16).all fun m => walk (decV m) (lenV m) cEndLE

end Sol.Tc.GemmFootE

namespace Sol.Tc.GemmGridE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunE
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmGridG (noGStOK)
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- The writes a state's step records. -/
def wrOf (s : TSt) : List SymGlobalWrite :=
  match s.cont with
  | .instr gi :: _ => ((iex s.regs gi).map (·.writes)).getD []
  | _ => []

/-- The writes the step `j` places into choice `m`'s tail records. -/
def wrAt (m j : Nat) : List SymGlobalWrite :=
  (((cstepN body iex (decV m) j cEndLE).bind (cdecode body)).map wrOf).getD []

/-- Choice 0's output writes, by store branch. -/
def wb : List (List SymGlobalWrite) := [9, 32, 55, 75].map (wrAt 0)

/-- Two writes, the same. -/
def wEq (w w' : SymGlobalWrite) : Bool :=
  symTermEq w.guard w'.guard && symTermEq w.addr w'.addr && w.width == w'.width && symTermEq w.val w'.val

/-- A write of a block whose branch choice `m` takes. -/
def wrIn (m : Nat) (w : SymGlobalWrite) : Bool :=
  (List.range 4).any fun b => !((bv m).getD b true) && (wb.getD b []).any (wEq w)

/-- From `c`, each of the next `n + 1` states' writes `wrIn m`. -/
def wrWalk (m : Nat) : Nat → CSt → Bool
  | 0, c => (((cdecode body c).map wrOf).getD []).all (wrIn m)
  | n + 1, c => (((cdecode body c).map wrOf).getD []).all (wrIn m) &&
      match ctstep body iex (decV m) c with
      | some (c', _) => wrWalk m n c'
      | none => true

def wrWalkOK : Bool := (List.range 16).all fun m => wrWalk m (lenV m) cEndLE

/-- A side of a test at least 0. -/
def nonneg (p : Poly) : Bool := decide (0 ≤ (ival Bd p).1)

/-- Within `[lo, hi]`. -/
def within (p : Poly) (lo hi : Int) : Bool := decide (lo ≤ (ival Bd p).1) && decide ((ival Bd p).2 ≤ hi)

/-- An output write's address: `pC + 2 (z M N + row N + col) + r`, `0 ≤ r ≤ 12`, `col` a multiple
of 8, its branch's test `col ≥ N ∨ row ≥ M`. -/
def certC (p X1 Y1 X2 Y2 : Poly) : Bool :=
  Y1 == nP && Y2 == mP && allDvd 8 X1 && nonneg X1 && nonneg X2 && allDvd 4 p &&
    within (sub p (add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP)) (mul X2 nP)) X1)))) 0 12

/-- Block `b`'s writes for thread `t`. -/
def wrCert (t b : Nat) : Bool :=
  (wb.getD b []).all fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
    match pev (CT t) w.addr, gCmp t (gsE.getD b .unknown) with
    | some p, some ((X1, Y1), (X2, Y2)) => certC p X1 Y1 X2 Y2
    | _, _ => false

/-- A copy's source: `pA + (128 * nT) (z M + row) + r` (`row < M`) or `pB + (128 * nT) (z N + row) + r`
(`row < N`), `0 ≤ r ≤ (128 * nT - 16)`. -/
def certAB (S X Y : Poly) : Bool :=
  nonneg X && ((Y == mP && within (sub S (add (scale 16 (atom 4)) (scale (128 * nT) (add (mul (atom 7) mP) X)))) 0 (128 * nT - 16)) ||
    (Y == nP && within (sub S (add (scale 16 (atom 5)) (scale (128 * nT) (add (mul (atom 7) nP) X)))) 0 (128 * nT - 16)))

def srcCert (t : Nat) : Bool := Sol.Tc.GemmInvG.cpaPos.all fun q =>
  match Sol.Tc.GemmAddrE.cpaCmp t q with
  | some (X, Y) => certAB (Sol.Tc.GemmAddrE.srcP t q) X Y
  | none => false

/-- The checks for threads `[32 a, 32 a + 32)`. -/
def thOK (a : Nat) : Bool := (List.range' (32 * a) 32).all fun t =>
  ((List.range 4).all fun b => wrCert t b) && srcCert t

end Sol.Tc.GemmGridE

namespace Sol.Tc.GemmFragE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmAddrE
open Sol.Tc.GemmInvG (cpaPos)
open Sol.Tc.GemmAddrG (ldEnt keyAt)
open Sol.Tc.GemmPosE
open Sol.Tc.GemmFragG (cpaKeyOK rowLoc rowOK ldI chosen chunk opKeys roA coA roB coB isAPlace keysOf RAf RBf boF)
open Sol.Tc.GemmEnvG (ldIdx)
open Sol.Tc.GemmAddrG (rowOp selVar isRow isZero)
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Poly (Poly pev ival eval InB allDvd sub add scale mul atom const asConst)

/-- The A tile's base for the CTA (`pA + 2 · (64 * nT) · (64 cx + M cz)`) and the B tile's. -/
def baseAP : Poly := add (scale 16 (atom 4)) (add (scale (8192 * nT) (atom 0)) (scale (128 * nT) (mul mP (atom 7))))

def baseBP : Poly := add (scale 16 (atom 5)) (add (scale (8192 * nT) (atom 1)) (scale (128 * nT) (mul nP (atom 7))))

/-- A copy source by tile and offset. -/
def locOf (p : Poly) : Bool × Nat :=
  match asConst (sub p baseAP) with
  | some o => (true, o.toNat)
  | none => match asConst (sub p baseBP) with
    | some o => (false, o.toNat)
    | none => (true, 0)

/-- `srcP` by the recorded key. -/
def srcPK (t i : Nat) : Poly :=
  match cpaSL.lookup (cpaKeyL.getD i (0, 0)) with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

/-- The row comparison by the recorded key. -/
def cmpK (t i : Nat) : Option (Poly × Poly) :=
  match cpaSL.lookup (cpaKeyL.getD i (0, 0)) with
  | some (_, _, P) => (jOf P).bind fun j => ((qsOf P)[j]?).bind (rowCmp t)
  | none => none

/-- The table (the full-tile launch's), and each source exactly its tile's base plus the offset. -/
def srcTOK : Bool := srcLT == ((List.range 128).map fun t => (List.range (8 * nT)).map fun i => locOf (srcPK t i)) &&
  (List.range 128).all fun t => (List.range (8 * nT)).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []

/-- A copy's tile row (offset over (128 * nT)) against `M` (A) or `N` (B), its row test. -/
def rtOK : Bool := (List.range 128).all fun t => (List.range (8 * nT)).all fun i =>
  let lo := (srcLT.getD t []).getD i (true, 0)
  cmpK t i == some (add (scale 64 (atom (if lo.1 then 0 else 1))) (const (lo.2 / (128 * nT) : Nat)), if lo.1 then mP else nP)

end Sol.Tc.GemmFragE

namespace Sol.Tc.GemmOutE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmGridE
open Sol.Tc.GemmOutG (cellOK valVars)
open Sol.Tc.Poly (Poly pev eval sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- C's cell of tile row `r`, column `cc`: `pC + 2 (z M N + (64 cx + r) N + 64 cy + cc)`. -/
def outPE (r cc : Nat) : Poly :=
  add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP))
    (mul (add (scale 64 (atom 0)) (const r)) nP)) (add (scale 64 (atom 1)) (const cc))))

/-- The tile's part of `outPE`. -/
def baseE : Poly :=
  add (scale 16 (atom 6)) (scale 2 (add (add (mul (atom 7) (mul mP nP))
    (mul (scale 64 (atom 0)) nP)) (scale 64 (atom 1))))

/-- The row and column a write polynomial names, read where `N = 128` and the other symbols are 0. -/
def decE (p : Poly) : Nat × Nat :=
  let v := (eval (fun j => if j = 10 then 15 else 0) (sub p baseE)).toNat
  (v / 256, v % 256 / 2)

/-- One write of block `b` for thread `t`. -/
def wOK (t b : Nat) (w : SymGlobalWrite) : Bool :=
  match valVars w.val, pev (CT t) w.addr, gCmp t (gsE.getD b .unknown) with
  | some ((s1, m1), (s2, m2)), some p, some ((X1, _), (X2, _)) =>
    let rc := decE p
    sub p (outPE rc.1 rc.2) == [] && decide (rc.1 < 64) && decide (rc.2 < 64) && rc.2 % 2 == 0 &&
      sub X2 (add (scale 64 (atom 0)) (const rc.1)) == [] &&
      sub X1 (add (scale 64 (atom 1)) (const (rc.2 / 8 * 8))) == [] &&
      cellOK t s1 m1 rc.1 rc.2 && cellOK t s2 m2 rc.1 (rc.2 + 1) &&
      decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6)
  | _, _, _ => false

/-- The output check for threads `[16 a, 16 a + 16)`. -/
def outPartE (a : Nat) : Bool :=
  (List.range' (16 * a) 16).all fun t => (List.range 4).all fun b => (wb.getD b []).all (wOK t b)

/-- The output cells, by block, write and thread, as `64 r + cc`. -/
def outCodesE : List Nat := (List.range 4).flatMap fun b => (wb.getD b []).flatMap fun w =>
  (List.range 128).map fun t => match pev (CT t) w.addr with
    | some p => 64 * (decE p).1 + (decE p).2
    | none => 0

def coverOKE : Bool := Sol.Tc.GemmAddrG.msort 12 outCodesE == (List.range 2048).map fun x => 2 * x

end Sol.Tc.GemmOutE

namespace Sol.Tc.GemmOutE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmGridE
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.GridSoundVal (SymGlobalWrite)

/-- Where choice `m`'s tail records block `b`'s writes, when it takes branch `b`. -/
def posT (m b : Nat) : Nat :=
  ([[9, 32, 55, 75], [0, 24, 47, 67], [9, 0, 41, 61], [0, 0, 33, 53], [9, 32, 0, 61], [0, 24, 0, 53],
    [9, 0, 0, 47], [0, 0, 0, 39], [9, 32, 55, 0], [0, 24, 47, 0], [9, 0, 41, 0], [0, 0, 33, 0],
    [9, 32, 0, 0], [0, 24, 0, 0], [9, 0, 0, 0], [0, 0, 0, 0]].getD m []).getD b 0

/-- The writes the tail step `j` of choice `m` records, by `tstep`. -/
def wrAtT (m j : Nat) : Option (List SymGlobalWrite) :=
  ((cstepN Sol.Tc.Gemm.body iex (decV m) j cEndLE).bind (cdecode Sol.Tc.Gemm.body)).bind fun s =>
    (tstep iex (decV m) s).map (·.2.writes)

/-- Two write lists, the same. -/
def wsEq (l l' : List SymGlobalWrite) : Bool := l.length == l'.length && (List.zip l l').all fun (w, w') => wEq w w'

def posOKE : Bool := (List.range 16).all fun m => (List.range 4).all fun b =>
  (bv m).getD b true || match wrAtT m (posT m b) with
    | some l => wsEq l (wb.getD b [])
    | none => false

end Sol.Tc.GemmOutE

namespace Sol.Tc.GemmErrE
open Sol.Tc.GemmRunG (nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open PtxSem.Semantics PtxSem.Symbolic
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmFragE Sol.Tc.GemmOutE
open Sol.Tc.GemmFragG (chunk RAf RBf boF keysOf)
open Sol.Tc.GemmOutG (addTree leaves leafRC cellOK srcTree valVars ldVar kIdx mmaSites)
open Sol.Tc.GemmErrG (addTreeH nodes height treesOK leafRowsOK)
open Sol.Tc.Poly (InB)
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmGridE PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

/-- The output half's `cvt`: to bf16, to nearest, no modifiers. -/
def cvtT (s m : Nat) : SymTerm :=
  .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m))

/-- Every output write's value is the pack of two such `cvt`s. -/
def cvtOK : Bool := (List.range 4).all fun b => (Sol.Tc.GemmGridE.wb.getD b []).all fun w => match valVars w.val with
  | some ((s1, m1), (s2, m2)) => symTermEq w.val (.app2 (.pack .b32) (cvtT s1 m1) (cvtT s2 m2))
  | none => false

end Sol.Tc.GemmErrE
