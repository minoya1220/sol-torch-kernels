import Sol.Tc.GemmRunG
import Sol.Tc.PolySound
import Reconstruct.TermEquiv
import Reconstruct.Bridge
import Sol.Tc.ExecIndep
import Sol.WarpEnv

/-! # What the kernel checks of the GEMM's trace, as definitions

Everything the checks in `GemmChecksG` are about, for any K with recorded tables (`GK`): the executor of
one instruction with the tables, the trace's states every 200 steps, the places of each kind of
instruction, and one Boolean for each fact the proofs need. Places and counts are linear in
`nT = K / 64`: the trace has `nEnd = 578 nT + 964` steps, `nT + 4` barriers, `nT + 2` commits, `8 nT`
copies and `16 nT + 4` `ldmatrix`. There is no proof in this file, so a check file needs only it. -/

set_option maxHeartbeats 0

namespace Sol.Tc.GemmRunG
export Sol.Tc.GemmRun (block ps K lanes shflSite isShfl sitesOf loopSites lsites Rec D)
end Sol.Tc.GemmRunG

variable [Sol.Tc.GemmRunG.GK]

namespace Sol.Tc.GemmRunG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRun (K block ps Rec)

def shflsL := recLG.1

def ldmL := recLG.2.1

def mmaL := recLG.2.2.1

def cpaL := recLG.2.2.2.1

def ldvL := recLG.2.2.2.2.1

def stwL := recLG.2.2.2.2.2

/-- The recorded tables. -/
def TL : TcCfg := { K := K, ldm := ldmL, mma := mmaL, cpa := cpaL, ldv := ldvL, stw := stwL }

/-- The recorded shuffle table. -/
def DL : ExecCfg := { packD := true, shfls := shflsL }

/-- One instruction of the trace: the proved executor with the recorded tables. -/
def iex (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi)

/-- The trace's start: the body, the initial registers. -/
def s0 : TSt := ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩

/-- `f` steps of the trace from `s` (`none` if it ends sooner). -/
def stepN : Nat → TSt → Option TSt
  | 0, s => some s
  | f + 1, s => match tstep iex decAllG s with
    | some (s', _) => stepN f s'
    | none => none

/-- The coded trace's start: the whole body, the initial registers. -/
def cs0 : CSt := ⟨[.sub []], initPureRegs0, false⟩

/-- The length of a stretch the kernel checks at once. -/
def stretch : Nat := 200

/-- States every `stretch` steps from `s`, `m` of them. -/
def ckFrom : Nat → CSt → List CSt
  | 0, _ => []
  | m + 1, s => s :: ckFrom m ((cstepN Sol.Tc.Gemm.body iex decAllG stretch s).getD s)

/-- The recorded state at step `200 j`. -/
def ck (j : Nat) : CSt := cksG.getD j cs0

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
  | m + 1, s => ginfo s :: match ctstep Sol.Tc.Gemm.body iex decAllG s with
    | some (s', _) => tabFrom m s'
    | none => []

/-- The table of stretch `j`. -/
def tab (j : Nat) : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabsG.getD j []

end Sol.Tc.GemmRunG

namespace Sol.Tc.GemmPosG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Sol.Tc.Gemm (body flat)

/-- The kinds of instruction the invariant tells apart. -/
inductive Kd where
  | bar | cpa | commit | wait (n : Nat) | ldm | mma | stvsh | stsh | ldvsh | other
  deriving DecidableEq, Repr

def kdOf : Instr → Kd
  | .bar .. => .bar
  | .cpAsync .. => .cpa
  | .cpAsyncCommit => .commit
  | .cpAsyncWait n => .wait n
  | .ldmatrix .. => .ldm
  | .mmaSync .. => .mma
  | .stv .shared .. => .stvsh
  | .st .shared .. => .stsh
  | .ldv .shared .. => .ldvsh
  | _ => .other

/-- The body's instruction at a site. -/
def instrAt (s : Nat) : Option GInstr := (flat body).find? (·.site = s)

/-- Sites are unique in the body, so a site names its instruction. -/
def sitesUnique : Bool := decide ((flat body).map (·.site)).Nodup

/-- Entry `k` of the trace's table. -/
def tabAt (k : Nat) : (Nat × Nat) × List Frame × Option Int × Option Int :=
  (tab (k / 200)).getD (k % 200) ((0, 0), [], none, none)

/-- The kind of instruction place `k` runs (`other` for a structural step). -/
def kdAt (k : Nat) : Kd :=
  match (tabAt k).1.1 with
  | 0 => .other
  | s + 1 => match instrAt s with
    | some g => kdOf g.instr
    | none => .other

/-- Place `k`'s continuation, by places in the body. -/
def frAt (k : Nat) : List Frame := (tabAt k).2.1

end Sol.Tc.GemmPosG

namespace Sol.Tc.GemmInvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
open Sol.Tc.Gemm (body flat)

/-- The trace's barriers. -/
def barsL : List Nat := [312, 551] ++ ((List.range (nT - 2)).map (1221 + 578 * ·)) ++
  [578 * nT + 7, 578 * nT + 527, 578 * nT + 700, 578 * nT + 760]

/-- The trace's `cp.async.commit_group`s. -/
def cmsL : List Nat := [381, 511] ++ ((List.range (nT - 2)).map (877 + 578 * ·)) ++ [578 * nT - 337, 578 * nT + 183]

/-- The trace's `cp.async.wait_group n`s, with `n`. -/
def waitsL : List (Nat × Nat) := [(549, 1)] ++ ((List.range (nT - 2)).map (1219 + 578 * ·, 1)) ++
  [(578 * nT + 5, 1), (578 * nT + 525, 1), (578 * nT + 698, 0)]

/-- The trace's `cp.async`s: tile 0, tile 1, then the loop's tiles. -/
def cpaPos : List Nat := [351, 355, 359, 363, 367, 371, 375, 378, 481, 485, 489, 493, 497, 501, 505, 509] ++
  (List.range (nT - 2)).flatMap fun j => [846, 850, 854, 858, 864, 868, 872, 875].map (578 * j + ·)

/-- The epilogue's first shared store. -/
def epiStart : Nat := 578 * nT + 728

/-- `body` is a sequence. -/
def _root_.Sol.Tc.GemmPosG.stmtTagIsSeq : Stmt → Bool
  | .seq _ _ => true
  | _ => false

/-- The places check against the kernel-checked table. -/
def placesOK : Bool :=
  (List.range nEnd).all fun k =>
    let kd := kdAt k
    (decide (kd = .bar) == barsL.contains k) &&
    (decide (kd = .commit) == cmsL.contains k) &&
    (decide (kd = .cpa) == cpaPos.contains k) &&
    (match kd with
      | .wait m => waitsL.contains (k, m)
      | _ => !(waitsL.map (·.1)).contains k) &&
    (decide (kd = .stsh) == decide (epiStart ≤ k ∧ k ≤ (578 * nT + 758) ∧ k % 2 = 0)) &&
    (k < epiStart || !(decide (kd = .stvsh)))

/-- The warp collectives the CTA proof handles (`TrCollOK`), as a check. -/
def trCollB : Instr → Bool
  | .ldmatrix tr ds _ => !tr && ds.length == 4
  | .mmaSync sp ty d _ _ _ f => decide (sp = .m16n8k16) && decide (ty = .bf16) && !f && d.length == 4
  | .bar sy _ _ => sy
  | .shfl .idx _ none _ (.imm b) (.imm c) (.imm z) => decide (b = 0) && decide (c = 31) && decide (z % 2 ^ 32 = 2 ^ 32 - 1)
  | _ => false

/-- Every warp collective of the body is one the CTA proof handles. -/
def collsOK : Bool := (flat body).all fun g => !(g.instr.collective?.isSome) || trCollB g.instr

/-- Barriers before place `k`: its phase. -/
def ph (k : Nat) : Nat := (barsL.filter (· < k)).length

/-- Commits before place `k`. -/
def cm (k : Nat) : Nat := (cmsL.filter (· < k)).length

/-- After the last wait before `k` (by `m`), the groups below `cm w - m` are done. -/
def lw (k : Nat) : Nat :=
  match (waitsL.filter (·.1 < k)).getLast? with
  | some (w, m) => cm w - m
  | none => 0

/-- A copy's 16-byte chunk: its stage and its index among the tile's eight copies. -/
def keyOf (q : Nat) : Nat × Nat :=
  let i := cpaPos.idxOf q
  (i / 8 % 3, i % 8)

/-- The site of the instruction at place `q`. -/
def stSite (q : Nat) : Nat := (tabAt q).1.1 - 1

/-- Phase (nT + 3) or later is from place (578 * nT + 701) on. -/
def ph7OK : Bool := (List.range (nEnd + 1)).all fun k => decide ((nT + 3) ≤ ph k) == decide ((578 * nT + 701) ≤ k)

/-- From place (578 * nT + 701) on, all commits are made and waited for; every copy comes before. -/
def lateOK : Bool := ((List.range 264).all fun j => cm ((578 * nT + 701) + j) == (nT + 2) && lw ((578 * nT + 701) + j) == (nT + 2)) &&
  cpaPos.all fun q => decide (cm q < (nT + 2))

end Sol.Tc.GemmInvG

namespace Sol.Tc.GemmThreadG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG
open Sol.Tc.Gemm (body flat)

/-- Only place 0 stands for the whole body (checked on the table). -/
def startOK : Bool := (List.range nEnd).all fun k => k == 0 || frAt k != [.sub []]

/-- Place by place: the commits, barriers and waits before it, and where the zero-fill lies. -/
def stepsOK : Bool := (List.range nEnd).all fun k =>
  cm (k + 1) == cm k + (if kdAt k = .commit then 1 else 0) &&
  ph (k + 1) == ph k + (if kdAt k = .bar then 1 else 0) &&
  lw (k + 1) == (match kdAt k with | .wait m => cm k - m | _ => lw k) &&
  decide (lw k ≤ cm k) &&
  (decide (kdAt k ≠ .stvsh) || decide (k < 312))

/-- A copy to a chunk that an earlier copy wrote comes in a later group, after a wait for the
earlier one's group. -/
def keysOK : Bool := cpaPos.all fun k => cpaPos.all fun q =>
  !(decide (q < k) && keyOf q == keyOf k) || (decide (cm q < cm k) && decide (cm q < lw k))

def coll4 : Instr → Bool
  | .ldmatrix .. | .mmaSync .. | .bar .. | .shfl .. => true
  | _ => false

def instrsOK : Bool := (flat body).all fun gi => gi.guard.isNone && (okI gi.instr || coll4 gi.instr)

/-- Every place before the end has a statement to run (checked on the table). -/
def frOK : Bool := (List.range nEnd).all fun k => frAt k != []

end Sol.Tc.GemmThreadG

namespace Sol.Tc.GemmWarpG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmThreadG
open Sol.Tc.Gemm (body flat)

/-- The GEMM's barriers are all `bar.sync 0`. -/
def barOK (gi : GInstr) : Bool :=
  match gi.instr with
  | .bar true (.imm 0) none => true
  | .bar .. => false
  | _ => true

def barsOK : Bool := (flat body).all barOK

end Sol.Tc.GemmWarpG

namespace Sol.Tc.GemmEpiG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmThreadG
open Sol.Tc.Gemm (body flat)

/-- Every `st.shared` of the body is a 64-bit store. -/
def stOK : Bool := (flat body).all fun g => match g.instr with
  | .st .shared t w _ _ => decide (t.width = .w64) && decide (w = .w64)
  | _ => true

/-- The zeroing stores of shared memory all come before place 3013. -/
def stvOK : Bool := (List.range nEnd).all fun k => kdAt k != .stvsh || decide (k < (578 * nT + 701))

end Sol.Tc.GemmEpiG

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv Sol.Tc.Poly

/-- The checker's record of the copy at place `q`: its shared and global address terms and size. -/
def cpaAt (q : Nat) : Option (SymTerm × SymTerm × Int) := cpaL.lookup ((tabAt q).1.1 - 1, (tabAt q).1.2)

/-- The shared address thread `t`'s copy at place `q` writes. -/
def dstN (t q : Nat) : Nat := match cpaAt q with | some (D, _, _) => ((evalTidOnly t D).getD 0).toNat | none => 0

/-- The global address it reads, as a polynomial in the launch's symbols. -/
def srcP (t q : Nat) : Poly := match cpaAt q with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

/-- Aligned, and the same chunk for the same stage chunk. -/
def alOK : Bool := (List.range 128).all fun t => (List.range (8 * nT)).all fun i =>
  dstN t (cpaPos.getD i 0) % 16 == 0 && dstN t (cpaPos.getD i 0) == dstN t (cpaPos.getD (i % 24) 0)

/-- A global address term: a polynomial at least `0`, of 16-byte multiples. -/
def srcOKp (t : Nat) (S : SymTerm) : Bool := match pev (CT t) S with
  | some p => decide (0 ≤ (ival Bd p).1) && allDvd 16 p
  | none => false

/-- The recorded copies: a tid-only shared address, a polynomial global address, size 16. -/
def cpaLOK : Bool := cpaL.all fun (_, D, S, z) => z == 16 && isTidOnlyIntTerm D &&
  (List.range 128).all fun t => (match evalTidOnly t D with | some x => decide (0 ≤ x) | none => false) &&
    srcOKp t S

/-- Every copy in the body is of 16 bytes, with a source size. -/
def sizeOK : Bool := (Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => match g.instr with
  | .cpAsync _ _ n ss => n == 16 && ss.isSome | _ => true

/-- The 16-byte chunks of the 128 threads' 24 stage chunks. -/
def slotL : List Nat := (List.range 3072).map fun j => dstN (j / 24) (cpaPos.getD (j % 24) 0) / 16

/-- Strictly increasing. -/
def chainLt : List Nat → Bool
  | a :: b :: l => decide (a < b) && chainLt (b :: l)
  | _ => true

/-- Merge, by fuel (the kernel reduces it). -/
def merge : Nat → List Nat → List Nat → List Nat
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l₂ => l₂
  | _ + 1, a :: l₁, [] => a :: l₁
  | f + 1, a :: l₁, b :: l₂ => if a ≤ b then a :: merge f l₁ (b :: l₂) else b :: merge f (a :: l₁) l₂

/-- Merge sort, by depth. -/
def msort : Nat → List Nat → List Nat
  | 0, l => l
  | d + 1, l => if l.length ≤ 1 then l else
      merge l.length (msort d (l.take (l.length / 2))) (msort d (l.drop (l.length / 2)))

def slotsOK : Bool := chainLt (msort 13 slotL)

end Sol.Tc.GemmAddrG

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-- The checker's key (site, occurrence) of the instruction at place `k`. -/
def keyAt (k : Nat) : Nat × Nat := ((tabAt k).1.1 - 1, (tabAt k).1.2)

/-- The row address thread `t` names at `ldmatrix` place `k`. -/
def ldAddr (k t : Nat) : Nat := match ldmL.lookup (keyAt k) with
  | some A => ((evalTidOnly t A).getD 0).toNat | none => 0

/-- The recorded row addresses: tid-only, with values for every thread. -/
def ldmLOK : Bool := ldmL.all fun (_, A) => isTidOnlyIntTerm A &&
  (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

/-- The `ldmatrix` places. -/
def ldPosOK : Bool := (List.range nEnd).all fun k => (kdAt k == .ldm) == ldmPosL.contains k

/-- The copy of the table's entry for place index `pi` and thread `t`: `64 o + i` for thread `o`, copy `i`. -/
def ldEnt (pi t : Nat) : Nat × Nat := let e := (ldTab.getD pi []).getD t 0; (e / 64, e % 64)

/-- The table's conditions. -/
def ldCond (k o i t : Nat) : Bool :=
  let q := cpaPos.getD i 0
  let p := ph k
  decide (o < 128) && decide (i < (8 * nT)) && dstN o q == ldAddr k t &&
  decide (1 ≤ p) && decide (p ≤ (nT + 2)) && decide (q < barsL.getD (p - 1) 0) &&
  decide (cm q < lw (barsL.getD (p - 1) 0 + 1)) &&
  cpaPos.all fun q' => !(keyOf q' == keyOf q && decide (q < q') && decide (q' ≤ barsL.getD p 0))

def ldOK : Bool := (List.range (16 * nT + 4)).all fun pi => (List.range 128).all fun t =>
  ldCond (ldmPosL.getD pi 0) (ldEnt pi t).1 (ldEnt pi t).2 t

/-- The waits' level only grows. -/
def lwMono : Bool := (List.range nEnd).all fun k => decide (lw k ≤ lw (k + 1))

/-- A place in phase `p ≥ 1` is past barrier `p - 1`. -/
def phLow : Bool := (List.range (nEnd + 1)).all fun k => decide (ph k = 0) || decide (barsL.getD (ph k - 1) 0 < k)

end Sol.Tc.GemmAddrG

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv Sol.Tc.Poly

/-- The place index of `ldmatrix` key `(site, n)`. -/
def ldIdx (site n : Nat) : Nat := ldmPosL.findIdx fun k => keyAt k == (site, n)

def ldIdxOK : Bool := (List.range (16 * nT + 4)).all fun pi => ldIdx (keyAt (ldmPosL.getD pi 0)).1 (keyAt (ldmPosL.getD pi 0)).2 == pi

/-- The items of the second layer and above. -/
def P1 : Var → Bool
  | .warpValue _ p 0 => p = 2 || p = 3 || p % 16 = 6 || p % 16 = 7 || p % 16 = 8 || p % 16 = 9
  | .warpValue _ p _ => p = 2 || p = 3
  | _ => false

/-- The recorded operand terms: at most four of each, reading no environment-dependent function and
none of the second layer's items. -/
def mmaLOK : Bool := mmaL.all fun (_, As, Bs, Cs) => decide (As.length ≤ 4) && decide (Bs.length ≤ 4) &&
  decide (Cs.length ≤ 4) && (As ++ Bs ++ Cs).all fun t => Sol.WarpEnv.envFreeT t && !t.mentions P1

end Sol.Tc.GemmEnvG

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)

/-- A site's `ldmatrix` places lie in distinct phases. -/
def ldSitePhOK : Bool := (ldmPosL.map fun k => ((keyAt k).1, ph k)).Nodup

end Sol.Tc.GemmEnvG

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc

def mmaPosOK : Bool := (List.range nEnd).all fun k => (kdAt k == .mma) == mmaPosL.contains k

/-- A site's `mma.sync` places lie in distinct phases. -/
def mmaSitePhOK : Bool := (mmaPosL.map fun k => ((keyAt k).1, ph k)).Nodup

/-- An `ldmatrix` result item. -/
def isRow : Var → Bool
  | .warpValue _ p 0 => p % 16 == 4
  | _ => false

/-- A variable (as its own low half), or the low (`false`) or high half of a pack of two
variables: the two and the half. -/
def selVar : SymTerm → Option (Var × Var × Bool)
  | .var x => some (x, x, false)
  | .app1 (.lo .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, false)
  | .app1 (.hi .b64) (.app2 (.packD .b64) (.var x) (.var y)) => some (x, y, true)
  | _ => none

/-- An operand term of that form over two row items. -/
def rowOp (t : SymTerm) : Bool := match selVar t with
  | some (x, y, _) => isRow x && isRow y
  | none => false

/-- The constant 0. -/
def isZero : SymTerm → Bool
  | .const z => decide (z = 0)
  | _ => false

/-- Four A operands, two B operands, four accumulators of 0. -/
def mmaShapeOK : Bool := mmaL.all fun (_, As, Bs, Cs) =>
  As.length == 4 && Bs.length == 2 && Cs.length == 4 && As.all rowOp && Bs.all rowOp &&
    Cs.all isZero

end Sol.Tc.GemmAddrG

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)

/-- Every table entry names a thread and a copy index. -/
def ldTabOK : Bool := ldTab.all fun row => row.all fun e => decide (e < 8192) && decide (e % 64 < 8 * nT)

end Sol.Tc.GemmEnvG

namespace Sol.Tc.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.SymTc

/-- Every shuffle of the body is at `shflSite`. -/
def shflSiteOK : Bool := (Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => !isShfl g.instr || g.site == shflSite

/-- A place at the shuffle's site comes before the first barrier. -/
def shflPosOK : Bool := (List.range nEnd).all fun k => (tabAt k).1.1 != shflSite + 1 || decide (k < 312)

end Sol.Tc.GemmAddrG

namespace Sol.Tc.GemmEpiTabG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv

/-- Thread `t`'s store address at site `s`. -/
def stA (t s : Nat) : Nat := match stwL.lookup s with | some (A, _) => ((evalTidOnly t A).getD 0).toNat | none => 0

/-- Thread `t`'s load address at site `s`. -/
def ldA (t s : Nat) : Nat := match ldvL.lookup s with | some A => ((evalTidOnly t A).getD 0).toNat | none => 0

/-- The recorded stores: sites 711 to 726, tid-only addresses with values for every thread. -/
def stwLOK : Bool := stwL.map (·.1) == List.range' 711 16 &&
  stwL.all fun (_, A, _) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

/-- The recorded loads: sites 749 to 756, tid-only addresses with values for every thread. -/
def ldvLOK : Bool := ldvL.map (·.1) == List.range' 749 8 &&
  ldvL.all fun (_, A) => isTidOnlyIntTerm A &&
    (List.range 128).all fun t => match evalTidOnly t A with | some x => decide (0 ≤ x) | none => false

/-- The stores' 8-byte slots, by `16 * thread + store`. -/
def stSlotL : List Nat := (List.range 2048).map fun e => stA (e / 16) (711 + e % 16) / 8

def stAlOK : Bool := (List.range 2048).all fun e => stA (e / 16) (711 + e % 16) % 8 == 0

def stSlotsOK : Bool := chainLt (msort 12 stSlotL)

/-- Load element `x` reads the cell of store `e`: the 8-byte block holding it. -/
def wrAt (x e : Nat) : Bool :=
  let A := ldA (x / 32) (749 + x / 4 % 8) + 4 * (x % 4)
  decide (e < 2048) && stA (e / 16) (711 + e % 16) == A - A % 8 && A % 4 == 0

/-- Each load element from `x` on in `l` checks. -/
def wrChk : Nat → List Nat → Bool
  | _, [] => true
  | x, e :: l => wrAt x e && wrChk (x + 1) l

/-- The writers of load elements `512 * n` to `512 * n + 511`. -/
def wrOK (n : Nat) : Bool := wrChk (512 * n) ((wrT.drop (512 * n)).take 512)

def wrLen : Bool := wrT.length == 4096

/-- The stores' places: (578 * nT + 728), (578 * nT + 730), ..., (578 * nT + 758), at sites 711 to 726. -/
def stPlOK : Bool := (List.range 16).all fun si => kdAt ((578 * nT + 728) + 2 * si) == .stsh && stSite ((578 * nT + 728) + 2 * si) == 711 + si

/-- The loads' places: after the last barrier, at sites 749 to 756. -/
def ldPlOK : Bool := (List.range nEnd).all fun k => kdAt k != .ldvsh || (decide ((578 * nT + 761) ≤ k) &&
  decide (749 ≤ stSite k) && decide (stSite k < 757))

end Sol.Tc.GemmEpiTabG

namespace Sol.Tc.GemmEnvG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG Sol.Tc.GemmEpiTabG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StepVal
open Sol.Tc.Gemm (body flat)

/-- No scalar `ld.shared`; every vector `ld.shared` loads four 32-bit elements. -/
def ldsOK : Bool := (flat body).all fun g => match g.instr with
  | .ld .shared .. => false
  | .ldv .shared t _ ds _ => decide (t.width = .w32) && ds.length == 4
  | _ => true

/-- Phase 8 is from place (578 * nT + 761) on. -/
def ph8OK : Bool := (List.range (nEnd + 1)).all fun k => (ph k == (nT + 4)) == decide ((578 * nT + 761) ≤ k)

end Sol.Tc.GemmEnvG

namespace Sol.Tc.GemmIexG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Sol.Tc.Gemm (body flat)

/-- The body loads nothing from global memory. -/
def noGLdOK : Bool := (flat body).all fun g => match g.instr with
  | .ld .global .. => false | .ldv .global .. => false | _ => true

end Sol.Tc.GemmIexG

namespace Sol.Tc.GemmFootG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.Poly

/-- The copies' cells: not constant source terms, each thread's source a polynomial in
`[0, 2^60 - 16)`, each cell the source plus twice its index. -/
def cpaCellOK : Bool := cpaL.all fun (_, _, S, z) => z == 16 &&
  (match S with | .const _ => false | _ => true) && (List.range 128).all fun t =>
    match pev (CT t) S with
    | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 16 < 2 ^ 60) &&
        (List.range 8).all fun c => c == 0 ||
          pev (CT t) (.app2 (.ibin .add ⟨.b, .w64⟩) S (.const (c * Width.w16.bytes))) == some (add p (const (2 * c)))
    | none => false

/-- The global vector store at place `578 nT + j`: its address terms polynomials with
values in `[0, 2^60 - 64)`. -/
def stvAt (j : Nat) : Bool :=
  match cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with
  | some c => match cdecode Sol.Tc.Gemm.body c with
    | some s => match s.cont with
      | .instr gi :: _ => match iex s.regs gi with
        | some r => r.stvBases.all fun b => decide (b.len * b.width.bytes ≤ 64) &&
            (List.range 128).all fun t =>
            match pev (CT t) b.addr with
            | some p => decide (0 ≤ (ival Bd p).1) && decide ((ival Bd p).2 + 64 < 2 ^ 60)
            | none => false
        | none => false
      | _ => false
    | none => false
  | none => false

/-- The global vector stores' places. -/
def stvPlOK : Bool := ((Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).all fun g => match g.instr with
    | .stv .global .. => [796, 808, 820, 831].contains g.site | _ => true) &&
  (List.range nEnd).all fun k => !([797, 809, 821, 832].contains (tabAt k).1.1) ||
    [(578 * nT + 896), (578 * nT + 919), (578 * nT + 942), (578 * nT + 962)].contains k

end Sol.Tc.GemmFootG

namespace Sol.Tc.GemmInstrG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG Sol.Tc.GemmInvG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmFootG Sol.Tc.GemmIexG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open Sol.Tc.Gemm (body flat)
open Sol.Tc.Poly (pev ival eval InB)

/-- The epilogue's items. -/
def Pep : Var → Bool
  | .warpValue _ p _ => p == 2 || p == 3
  | _ => false

/-- The recorded shuffle, and the stores' value terms free of the epilogue's items. -/
def tabOK : Bool :=
  (shflsL.all fun (s, T) => s == shflSite && match T with | .const 0 => true | _ => false) &&
  stwL.all fun (_, _, V) => Sol.WarpEnv.envFreeT V && !V.mentions Pep

end Sol.Tc.GemmInstrG

namespace Sol.Tc.GemmGridG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmPosG Sol.Tc.GemmFootG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StmtCert

/-- The body stores nothing to global memory but by `st.global.v`. -/
def noGStOK : Bool := (flat body).all fun g => match g.instr with
  | .st .global .. => false | _ => true

/-- The writes the step at `578 nT + j` records. -/
def wrList (j : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with
  | some c => match cdecode body c with
    | some s => match s.cont with
      | .instr gi :: _ => (iex s.regs gi).map (·.writes)
      | _ => none
    | none => none
  | none => none

/-- Thread `t`'s write address polynomial: 4-aligned, in the C tensor `[pC, pC + 2 M N)`. -/
def inC (p : Sol.Tc.Poly.Poly) : Bool :=
  allDvd 4 p && decide (0 ≤ (ival Bd (sub p (scale 16 (atom 6)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 6)) (scale 8192 (mul (mul mP nP) zP))) (add p (const 4)))).1)

/-- The output writes: 16 per thread, 32-bit, unguarded, each address of threads `[32 a, 32 a + 32)` a
polynomial in C. -/
def wrCheck (a : Nat) (ws : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) : Bool :=
  ws.length == 16 && ws.all (fun w => w.width == .w32 && (match w.guard with | .const 1 => true | _ => false) &&
      (List.range' (32 * a) 32).all fun t => match pev (CT t) w.addr with
        | some p => inC p
        | none => false)

/-- `wrCheck` for threads `[32 a, 32 a + 32)`, run in `GemmGridP0G` to `GemmGridP3G`. -/
def wrOK (a : Nat) : Bool :=
  match wrList 896, wrList 919, wrList 942, wrList 962 with
  | some l1, some l2, some l3, some l4 => wrCheck a (l1 ++ l2 ++ l3 ++ l4)
  | _, _, _, _ => false

/-- A copy source polynomial in the A tensor `[pA, pA + 2 M K)` or the B tensor `[pB, pB + 2 N K)`. -/
def inAB (p : Sol.Tc.Poly.Poly) : Bool :=
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 4)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 4)) (scale (8192 * nT) (mul mP zP))) (add p (const 16)))).1)) ||
  (decide (0 ≤ (ival Bd (sub p (scale 16 (atom 5)))).1) &&
    decide (0 ≤ (ival Bd (sub (add (scale 16 (atom 5)) (scale (8192 * nT) (mul nP zP))) (add p (const 16)))).1))

/-- The copy sources of threads `[32 a, 32 a + 32)` in A or B. -/
def srcRangeOK (a : Nat) : Bool := (List.range' (32 * a) 32).all fun t => cpaPos.all fun q => inAB (srcP t q)

end Sol.Tc.GemmGridG

namespace Sol.Tc.GemmFragG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const asConst)

def cpaKeyOK : Bool := (List.range (8 * nT)).all fun i => cpaKeyL.getD i (0, 0) == keyAt (cpaPos.getD i 0)

/-- The A tile's base for the CTA (`pA + 2 · (64 * nT) · 64 cx`) and the B tile's (`pB + 2 · (64 * nT) · 64 cy`). -/
def baseAP : Sol.Tc.Poly.Poly := add (scale 16 (atom 4)) (add (scale (8192 * nT) (atom 0)) (scale (8192 * nT) (mul mP (atom 7))))

def baseBP : Sol.Tc.Poly.Poly := add (scale 16 (atom 5)) (add (scale (8192 * nT) (atom 1)) (scale (8192 * nT) (mul nP (atom 7))))

/-- A copy source by tile and offset: `(true, o)` for the A tile's base plus `o`, `(false, o)` for B's. -/
def locOf (p : Sol.Tc.Poly.Poly) : Bool × Nat :=
  match asConst (sub p baseAP) with
  | some o => (true, o.toNat)
  | none => match asConst (sub p baseBP) with
    | some o => (false, o.toNat)
    | none => (true, 0)

/-- `srcP` by the recorded key. -/
def srcPK (t i : Nat) : Sol.Tc.Poly.Poly :=
  match cpaL.lookup (cpaKeyL.getD i (0, 0)) with | some (_, S, _) => (pev (CT t) S).getD [] | none => []

/-- The table, and each source exactly its tile's base plus the offset. -/
def srcTOK : Bool := srcLT == ((List.range 128).map fun t => (List.range (8 * nT)).map fun i => locOf (srcPK t i)) &&
  (List.range 128).all fun t => (List.range (8 * nT)).all fun i =>
    let lo := locOf (srcPK t i)
    sub (srcPK t i) (add (if lo.1 then baseAP else baseBP) (const lo.2)) == []

/-- The tile and offset of row `t` (`32 w + jj`) of the `ldmatrix` at place index `pi`. -/
def rowLoc (pi t : Nat) : Bool × Nat := let e := ldEnt pi t; (srcLT.getD e.1 []).getD e.2 (true, 0)

/-- Row and column offsets of an `ldmatrix.x4` lane's row: A's 16×16 block (matrices by rows, then
columns), B's two 8×16 blocks (rows 0-7 and 16-23 of a 32-row strip, by columns). -/
def roA (u : Nat) : Nat := u % 16

def coA (u : Nat) : Nat := 8 * (u / 16)

def roB (u : Nat) : Nat := u % 8 + 16 * (u / 16)

def coB (u : Nat) : Nat := 8 * (u % 16 / 8)

def isAPlace (pi : Nat) : Bool := (rowLoc pi 0).1

/-- Each `ldmatrix` row's tile and offset, from its warp's first. -/
def rowOK : Bool := (List.range (16 * nT + 4)).all fun pi => (List.range 128).all fun t =>
  (rowLoc pi t).1 == isAPlace pi &&
  (rowLoc pi t).2 == (rowLoc pi (t / 32 * 32)).2 +
    2 * (if isAPlace pi then (64 * nT) * roA (t % 32) + coA (t % 32) else (64 * nT) * roB (t % 32) + coB (t % 32))

def ldKeyOK : Bool := ldKeyL == ldmPosL.map keyAt

/-- The `ldmatrix` place index of a key, by the table. -/
def ldI (s n : Nat) : Nat := ldKeyL.findIdx (· == (s, n))

/-- The variable an operand term reads. -/
def chosen (t : SymTerm) : Option Var := (selVar t).map fun (x, y, hi) => if hi then y else x

/-- The k-chunk an `mma` covers: 16 columns, `4 n` plus its position in the loop body. -/
def chunk (s n : Nat) : Nat := 4 * n + (if s < 490 then 0 else if s < 540 then 1 else if s < 600 then 2 else 3)

/-- The A and B `ldmatrix` keys an `mma` reads, and B's first register. -/
def opKeys (As Bs : List SymTerm) : Option ((Nat × Nat) × (Nat × Nat) × Nat) :=
  match (As.head?.bind chosen), (Bs.head?.bind chosen) with
  | some (.warpValue sa pa 0), some (.warpValue sb pb 0) => some ((sa, pa / 256), (sb, pb / 256), pb / 16 % 16)
  | _, _ => none

/-- Every `mma`'s operands: A the four registers of one `ldmatrix`, B two consecutive ones of
another; the A rows' block at A's row `RA` and column `16 chunk`, B's at B's row `RB`. -/
def opOK : Bool := mmaL.all fun ((s, n), As, Bs, _) =>
  match opKeys As Bs with
  | some ((sa, na), (sb, nb), bo) =>
    As.length == 4 && Bs.length == 2 && (bo == 0 || bo == 2) &&
    (List.range 4).all (fun j => (As[j]?.bind chosen) == some (tcVar sa 4 j na)) &&
    (List.range 2).all (fun j => (Bs[j]?.bind chosen) == some (tcVar sb 4 (bo + j) nb)) &&
    isAPlace (ldI sa na) && !isAPlace (ldI sb nb) && decide (ldI sa na < (16 * nT + 4)) && decide (ldI sb nb < (16 * nT + 4)) &&
    (List.range 4).all fun w =>
      let a := (rowLoc (ldI sa na) (32 * w)).2
      let b := (rowLoc (ldI sb nb) (32 * w)).2
      a % 2 == 0 && a / 2 % (64 * nT) == 16 * chunk s n && b % 2 == 0 && b / 2 % (64 * nT) == 16 * chunk s n
  | none => false

/-- An `mma`'s operand keys and B's first register, by its key. -/
def keysOf (s n : Nat) : Option ((Nat × Nat) × (Nat × Nat) × Nat) :=
  (mmaL.lookup (s, n)).bind fun x => opKeys x.1 x.2.1

/-- The A row of warp `w`'s block at `mma` key `(s, n)`. -/
def RAf (s n w : Nat) : Nat := match keysOf s n with
  | some ((sa, na), _, _) => (rowLoc (ldI sa na) (32 * w)).2 / 2 / (64 * nT)
  | none => 0

/-- The B row of the block. -/
def RBf (s n w : Nat) : Nat := match keysOf s n with
  | some (_, (sb, nb), _) => (rowLoc (ldI sb nb) (32 * w)).2 / 2 / (64 * nT)
  | none => 0

/-- B's first register: 0 or 2. -/
def boF (s n : Nat) : Nat := match keysOf s n with
  | some (_, _, bo) => bo
  | none => 0

end Sol.Tc.GemmFragG

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmFragG Sol.Tc.GemmGridG Sol.Tc.GemmEpiTabG
open Sol.Tc.Poly (pev eval sub add scale mul atom const)

/-- A tree of exact f32 additions over 0 and `mma` products. -/
def addTree : SymTerm → Bool
  | .const 0 => true
  | .var (.warpValue _ p 0) => p % 16 == 6
  | .app2 (.fbin .add m .f32) a b => !m.sat && addTree a && addTree b
  | _ => false

/-- Its product leaves, in order. -/
def leaves : SymTerm → List Var
  | .var v => [v]
  | .app2 _ a b => leaves a ++ leaves b
  | _ => []

/-- The `mma` sites, in order. -/
def mmaSites : List Nat := (mmaL.take 32).map (·.1.1)

/-- An `mma` key's table index. -/
def kIdx (s n : Nat) : Nat := 32 * n + mmaSites.idxOf s

def rowTOK : Bool := rowTG == (List.range (32 * nT)).map fun ki =>
  (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w, RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
    boF (mmaSites.getD (ki % 32) 0) (ki / 32))

/-- An output half: the bf16 conversion of an epilogue load element. -/
def ldVar : SymTerm → Option (Nat × Nat)
  | .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m)) =>
    if md.sat then none else some (s, m)
  | _ => none

/-- An output write's value: two halves. -/
def valVars : SymTerm → Option ((Nat × Nat) × (Nat × Nat))
  | .app2 (.pack .b32) a b => match ldVar a, ldVar b with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

def wrT2OK : Bool := wrT2G.flatten == wrT && wrT2G.length == 128 && wrT2G.all (·.length == 32)

/-- The stored sum a load element of thread `t` reads: the writer thread, and the tree. -/
def srcTree (t s m : Nat) : Option (Nat × SymTerm) :=
  let e := (wrT2G.getD t []).getD (4 * (s - 749) + (m - 2)) 0
  let h := (ldA t s + 4 * (m - 2)) % 8 / 4
  match stwL.lookup (711 + e % 16) with
  | some (_, .app2 (.pack .b64) T0 T1) => some (e / 16 % 128, if h = 0 then T0 else T1)
  | _ => none

/-- A product leaf of writer `o`'s tree: its A row, B row and k-chunk. -/
def leafRC (o : Nat) : Var → Option (Nat × Nat × Nat)
  | .warpValue s p 0 =>
    if p % 16 = 6 ∧ p / 16 % 16 < 4 ∧ (mmaL.lookup (s, p / 256)).isSome ∧ mmaSites.idxOf s < 32 ∧ p / 256 < nT then
      let (ra, rb, bo) := (rowTG.getD (kIdx s (p / 256)) []).getD (o / 32) (0, 0, 0)
      let j := p / 16 % 16
      some (ra + (o % 32 / 4 + 8 * (j / 2)), rb + (2 * (o % 32 % 4) + j % 2) + 8 * bo, chunk s (p / 256))
    else none
  | _ => none

/-- One output column of row `r`: a tree whose 16 leaves are row `r` of A against row `cc` of B, one
leaf per k-chunk. -/
def cellOK (t s m r cc : Nat) : Bool :=
  match srcTree t s m with
  | some (o, T) => addTree T && (leaves T).length == (4 * nT) &&
    (leaves T).all (fun v => match leafRC o v with
      | some (ra, rb, _) => ra == r && rb == cc
      | none => false) &&
    (List.range (4 * nT)).all fun ch => ((leaves T).map fun v => ((leafRC o v).map (·.2.2)).getD 99).count ch == 1
  | none => false

def wrLitOK : Bool :=
  match wrList 896, wrList 919, wrList 942, wrList 962 with
  | some l1, some l2, some l3, some l4 => wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

/-- The C cell polynomial of tile row `r`, column `cc`:
`pC + 2 (64 n (64 m cz + 64 cx + r) + 64 cy + cc)`, with `m = mP`, `n = nP` tiles. -/
def outP (r cc : Nat) : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (add (scale 128 (atom 1)) (add (scale (128 * r) nP) (const (2 * cc))))))

/-- The tile's part of `outP`. -/
def baseCP : Sol.Tc.Poly.Poly :=
  add (scale 16 (atom 6)) (add (scale 8192 (mul (mul mP nP) (atom 7))) (add (scale 8192 (mul (atom 0) nP))
    (scale 128 (atom 1))))

/-- The tile row and column a write polynomial names, read at all symbols 0 (so `nP = 1`). -/
def decRC (p : Sol.Tc.Poly.Poly) : Nat × Nat :=
  let v := (eval (fun _ => 0) (sub p baseCP)).toNat
  (v / 128, v % 128 / 2)

/-- The output check for threads `[16 a, 16 a + 16)`: each write's address is `outP r cc` for an even
`cc`, and its two halves are columns `cc`, `cc + 1` of row `r`. -/
def outPart (a : Nat) : Bool := wrLitG.all fun (ad, v) => match valVars v with
  | some ((s1, m1), (s2, m2)) => (List.range' (16 * a) 16).all fun t => match pev (CT t) ad with
    | some p =>
      let rc := decRC p
      Sol.Tc.Poly.sub p (outP rc.1 rc.2) == [] && decide (rc.1 < 64) && rc.2 % 2 == 0 &&
        cellOK t s1 m1 rc.1 rc.2 && cellOK t s2 m2 rc.1 (rc.2 + 1) &&
        decide (749 ≤ s1 ∧ s1 < 757 ∧ 2 ≤ m1 ∧ m1 < 6 ∧ 749 ≤ s2 ∧ s2 < 757 ∧ 2 ≤ m2 ∧ m2 < 6)
    | none => false
  | none => false

end Sol.Tc.GemmOutG

namespace Sol.Tc.GemmErrG
open PtxSem.Semantics PtxSem.Symbolic
open Sol.Tc.GemmOutG (leaves)

/-- An add tree of the kernel's epilogue: `add.f32` (to nearest, no `.ftz`) over 0 and `mma` products. -/
def addTreeH : SymTerm → Bool
  | .const 0 => true
  | .var (.warpValue _ p 0) => p % 16 == 6
  | .app2 (.fbin .add m .f32) a b => m == {} && addTreeH a && addTreeH b
  | _ => false

def nodes : SymTerm → Nat
  | .app2 _ a b => nodes a + nodes b + 1
  | _ => 0

def height : SymTerm → Nat
  | .app2 _ a b => max (height a) (height b) + 1
  | _ => 0

end Sol.Tc.GemmErrG

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmInvG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmGridG Sol.Tc.GemmFootG

/-- The writes the step at `578 nT + j` records, by `tstep`. -/
def wrAt' (j : Nat) : Option (List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite) :=
  match cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with
  | some c => (cdecode Sol.Tc.Gemm.body c).bind fun s => (tstep iex decAllG s).map (·.2.writes)
  | none => none

def wrAtOK : Bool :=
  match wrAt' 896, wrAt' 919, wrAt' 942, wrAt' 962 with
  | some l1, some l2, some l3, some l4 => wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val
  | _, _, _, _ => false

/-- The output cells, by write and thread, as `64 r + cc`. -/
def outCodes : List Nat := wrLitG.flatMap fun (ad, _) => (List.range 128).map fun t =>
  match Sol.Tc.Poly.pev (CT t) ad with
  | some p => 64 * (decRC p).1 + (decRC p).2
  | none => 0

def coverOK : Bool := msort 12 outCodes == (List.range 2048).map fun x => 2 * x

end Sol.Tc.GemmOutG

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmFragG Sol.Tc.GemmGridG
open Sol.Tc.Poly (pev eval InB sub add scale mul atom const)
open Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal

/-- Each stored pair is two such trees. -/
def stwTreesOK : Bool := stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => addTree T0 && addTree T1 && !(leaves T0).isEmpty && !(leaves T1).isEmpty
  | _ => false

end Sol.Tc.GemmOutG

namespace Sol.Tc.GemmErrG
open PtxSem.Semantics PtxSem.Symbolic
open Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG Sol.Tc.GemmFragG
open Sol.Tc.GemmGridG Sol.Tc.GemmOutG
open Sol.Tc.Poly (InB)
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal

/-- Every stored pair is two add trees with 16 nodes and height at most nH. -/
def treesOK : Bool := stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => addTreeH T0 && addTreeH T1 && nodes T0 == (4 * nT) && nodes T1 == (4 * nT) &&
      decide (height T0 ≤ nH) && decide (height T1 ≤ nH)
  | _ => false

/-- The output half's `cvt`: to bf16, to nearest, no modifiers. -/
def cvtT (s m : Nat) : SymTerm :=
  .app1 (.cvtData none {} (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m))

/-- Every output write's value is the pack of two such `cvt`s. -/
def cvtOK : Bool := wrLitG.all fun (_, v) => match valVars v with
  | some ((s1, m1), (s2, m2)) => symTermEq v (.app2 (.pack .b32) (cvtT s1 m1) (cvtT s2 m2))
  | none => false

/-- Every leaf of every stored tree, for every writer, names rows inside the tiles, and each tree has
16 leaves. -/
def leafRowsOK : Bool := (List.range 128).all fun o => stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => (leaves T0).length == (4 * nT) && (leaves T1).length == (4 * nT) &&
      (leaves T0 ++ leaves T1).all fun v => match leafRC o v with
        | some (ra, rb, _) => decide (ra < 64) && decide (rb < 64)
        | none => false
  | _ => false

end Sol.Tc.GemmErrG
