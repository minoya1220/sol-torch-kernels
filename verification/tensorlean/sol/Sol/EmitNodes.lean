import Sol.AddBody
import Sol.Cmp16ABody
import Sol.Cmp16BBody
import Sol.Cmp16Body
import Sol.Cmp16MxBody
import Sol.Cmp16NxBody
import Sol.Cmp16SSBody
import Sol.CmpABody
import Sol.CmpBBody
import Sol.CmpBody
import Sol.CmpMxBody
import Sol.CmpNxBody
import Sol.CmpSSBody
import Sol.F32WBody
import Sol.T16WBody
import Reconstruct.StmtElab
import Sol.NzDiv2
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-!
# Emitter for the elementwise templates' `*Nodes` files

Runs the symbolic executor on one kernel per template, along each path the template covers, and
prints the terms and per-path records that the template's `*Nodes` file holds. It proves nothing:
the template's `PathsOk` checks the records against the executor in the Lean kernel.

`lake env lean --run Sol/EmitNodes.lean F32M` prints the terms for `Sol/F32MNodes.lean`; `kernels`
lists the names. The `*Nodes` files give each stored value as the op's term function.
-/

namespace Sol.EmitNodes

/-- One template's kernel and how its paths branch: `vec` false guards reach the full window, one
false and one true guard reach the tail, which then asks one guard for each of `lanes` elements. The
emitter prints tails of 0 to `tails - 1` elements. -/
structure Kernel where
  body : Stmt
  ps : List ParamSpec
  rw : SymTerm → SymTerm
  vec : Nat
  lanes : Nat
  tails : Nat

/-- The kernels' parameter lists: `p` pointers, then 32-bit words up to byte offset `last`. -/
def params (p last : Nat) : List ParamSpec :=
  (List.range p).map (fun i => (8 * i, .w64, true)) ++
    (List.range ((last - 8 * p) / 4 + 1)).map fun i => (8 * p + 4 * i, .w32, true)

def block : Dim3 := ⟨256, 1, 1⟩

def bB16A : Stmt := stmt_of% (include_str "add_bf16_bc01.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bB16B : Stmt := stmt_of% (include_str "add_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bB16M : Stmt := stmt_of% (include_str "add_bf16_cs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bB16N : Stmt := stmt_of% (include_str "add_bf16_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32 : Stmt := stmt_of% (include_str "add_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32A : Stmt := stmt_of% (include_str "add_f32_bc01.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32B : Stmt := stmt_of% (include_str "add_f32_bcb.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32M : Stmt := stmt_of% (include_str "add_f32_cs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32N : Stmt := stmt_of% (include_str "add_f32_sc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32O : Stmt := stmt_of% (include_str "add_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32Int32Int32_Int32Int32_0"
def bF32Q : Stmt := stmt_of% (include_str "neg_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"
def bF32S : Stmt := stmt_of% (include_str "neg_f32_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def bF32S3 : Stmt := stmt_of% (include_str "addcmul_f32_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32SS : Stmt := stmt_of% (include_str "add_f32_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bF32T : Stmt := stmt_of% (include_str "addcmul_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32U : Stmt := stmt_of% (include_str "neg_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def bF32XCCS : Stmt := stmt_of% (include_str "clamp_f32_ccs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32XCSC : Stmt := stmt_of% (include_str "clamp_f32_csc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32XCSS : Stmt := stmt_of% (include_str "clamp_f32_css.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32XSCC : Stmt := stmt_of% (include_str "clamp_f32_scc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32XSCS : Stmt := stmt_of% (include_str "clamp_f32_scs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bF32XSSC : Stmt := stmt_of% (include_str "clamp_f32_ssc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16 : Stmt := stmt_of% (include_str "clamp_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16S : Stmt := stmt_of% (include_str "clamp_bf16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XCCS : Stmt := stmt_of% (include_str "clamp_bf16_ccs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XCSC : Stmt := stmt_of% (include_str "clamp_bf16_csc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XCSS : Stmt := stmt_of% (include_str "clamp_bf16_css.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XSCC : Stmt := stmt_of% (include_str "clamp_bf16_scc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XSCS : Stmt := stmt_of% (include_str "clamp_bf16_scs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bT16XSSC : Stmt := stmt_of% (include_str "clamp_bf16_ssc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bUnSym : Stmt := stmt_of% (include_str "neg_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def bV1 : Stmt := stmt_of% (include_str "add_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bV1H : Stmt := stmt_of% (include_str "add_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bV1HT : Stmt := stmt_of% (include_str "clamp_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bV1HU : Stmt := stmt_of% (include_str "neg_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def bV1T : Stmt := stmt_of% (include_str "clamp_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bV1U : Stmt := stmt_of% (include_str "neg_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

def kernels : List (String × Kernel) := [
  ("AddSym", ⟨AddBf16.body, params 3 48, nzRewrite 28, 4, 8, 8⟩),
  ("B16A", ⟨bB16A, params 3 48, nzRewrite 28, 3, 8, 9⟩),
  ("B16B", ⟨bB16B, params 3 48, nzRewrite 28, 3, 8, 9⟩),
  ("B16M", ⟨bB16M, params 3 52, nzRewrite 28, 3, 8, 9⟩),
  ("B16N", ⟨bB16N, params 3 52, nzRewrite 28, 3, 8, 9⟩),
  ("Cmp", ⟨CmpBody.eq, params 3 48, nzRewrite 28, 4, 4, 5⟩),
  ("Cmp16", ⟨Cmp16Body.eq, params 3 48, nzRewrite 28, 4, 8, 9⟩),
  ("Cmp16A", ⟨Cmp16ABody.eq, params 3 48, nzRewrite 28, 3, 8, 9⟩),
  ("Cmp16B", ⟨Cmp16BBody.eq, params 3 48, nzRewrite 28, 3, 8, 9⟩),
  ("Cmp16Mx", ⟨Cmp16MxBody.eq, params 3 52, nzRewrite 28, 3, 8, 9⟩),
  ("Cmp16Nx", ⟨Cmp16NxBody.eq, params 3 52, nzRewrite 28, 3, 8, 9⟩),
  ("Cmp16SS", ⟨Cmp16SSBody.eq, params 3 56, nzRewrite 28, 2, 8, 9⟩),
  ("CmpA", ⟨CmpABody.eq, params 3 48, nzRewrite 28, 3, 4, 5⟩),
  ("CmpB", ⟨CmpBBody.eq, params 3 48, nzRewrite 28, 3, 4, 5⟩),
  ("CmpMx", ⟨CmpMxBody.eq, params 3 52, nzRewrite 28, 3, 4, 5⟩),
  ("CmpNx", ⟨CmpNxBody.eq, params 3 52, nzRewrite 28, 3, 4, 5⟩),
  ("CmpSS", ⟨CmpSSBody.eq, params 3 56, nzRewrite 28, 2, 4, 5⟩),
  ("F32", ⟨bF32, params 3 48, nzRewrite 28, 4, 4, 5⟩),
  ("F32A", ⟨bF32A, params 3 48, nzRewrite 28, 3, 4, 5⟩),
  ("F32B", ⟨bF32B, params 3 48, nzRewrite 28, 3, 4, 5⟩),
  ("F32M", ⟨bF32M, params 3 52, nzRewrite 28, 3, 4, 5⟩),
  ("F32N", ⟨bF32N, params 3 52, nzRewrite 28, 3, 4, 5⟩),
  ("F32O", ⟨bF32O, params 3 64, nzRewrite2 28 36, 4, 4, 5⟩),
  ("F32Q", ⟨bF32Q, params 2 48, nzRewrite2 20 28, 3, 4, 5⟩),
  ("F32S", ⟨bF32S, params 2 40, nzRewrite 20, 2, 4, 5⟩),
  ("F32S3", ⟨bF32S3, params 4 72, nzRewrite 36, 2, 4, 5⟩),
  ("F32SS", ⟨bF32SS, params 3 56, nzRewrite 28, 2, 4, 5⟩),
  ("F32T", ⟨bF32T, params 4 60, nzRewrite 36, 5, 4, 5⟩),
  ("F32U", ⟨bF32U, params 2 36, nzRewrite 20, 3, 4, 5⟩),
  ("F32W", ⟨F32WBody.whr, params 4 60, nzRewrite 36, 5, 4, 5⟩),
  ("F32XCCS", ⟨bF32XCCS, params 4 64, nzRewrite 36, 4, 4, 5⟩),
  ("F32XCSC", ⟨bF32XCSC, params 4 64, nzRewrite 36, 4, 4, 5⟩),
  ("F32XCSS", ⟨bF32XCSS, params 4 68, nzRewrite 36, 3, 4, 5⟩),
  ("F32XSCC", ⟨bF32XSCC, params 4 64, nzRewrite 36, 4, 4, 5⟩),
  ("F32XSCS", ⟨bF32XSCS, params 4 68, nzRewrite 36, 3, 4, 5⟩),
  ("F32XSSC", ⟨bF32XSSC, params 4 68, nzRewrite 36, 3, 4, 5⟩),
  ("T16", ⟨bT16, params 4 60, nzRewrite 36, 5, 8, 9⟩),
  ("T16S", ⟨bT16S, params 4 72, nzRewrite 36, 2, 8, 9⟩),
  ("T16W", ⟨T16WBody.whrB, params 4 60, nzRewrite 36, 5, 8, 9⟩),
  ("T16XCCS", ⟨bT16XCCS, params 4 64, nzRewrite 36, 4, 8, 8⟩),
  ("T16XCSC", ⟨bT16XCSC, params 4 64, nzRewrite 36, 4, 8, 8⟩),
  ("T16XCSS", ⟨bT16XCSS, params 4 68, nzRewrite 36, 3, 8, 8⟩),
  ("T16XSCC", ⟨bT16XSCC, params 4 64, nzRewrite 36, 4, 8, 8⟩),
  ("T16XSCS", ⟨bT16XSCS, params 4 68, nzRewrite 36, 3, 8, 8⟩),
  ("T16XSSC", ⟨bT16XSSC, params 4 68, nzRewrite 36, 3, 8, 8⟩),
  ("UnSym", ⟨bUnSym, params 2 36, nzRewrite 20, 3, 8, 8⟩),
  ("V1", ⟨bV1, params 3 48, nzRewrite 28, 2, 4, 5⟩),
  ("V1H", ⟨bV1H, params 3 48, nzRewrite 28, 2, 4, 5⟩),
  ("V1HT", ⟨bV1HT, params 4 60, nzRewrite 36, 2, 4, 5⟩),
  ("V1HU", ⟨bV1HU, params 2 36, nzRewrite 20, 2, 4, 5⟩),
  ("V1T", ⟨bV1T, params 4 60, nzRewrite 36, 2, 4, 5⟩),
  ("V1U", ⟨bV1U, params 2 36, nzRewrite 20, 2, 4, 5⟩)]

/-- Runs `s`, taking one decision of `ds` for each branch that the executor cannot merge. Returns the
result, the unused decisions and the guards decided. -/
partial def trace (k : Kernel) (ds : List Bool) (pr : PureRegs) :
    Stmt → Option (PureExecResult × List Bool × List SymTerm)
  | .seq a b => do
    let (o₁, ds₁, g₁) ← trace k ds pr a
    let (o₂, ds₂, g₂) ← trace k ds₁ o₁.regs b
    pure (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩, ds₂, g₁ ++ g₂)
  | .ite c a b =>
    match pureExecStmt block k.ps pr (.ite c a b) with
    | some r => some (r, ds, [])
    | none => match ds with
      | d :: rest => do
        let (o, ds', gs) ← trace k rest pr (if d then a else b)
        pure (o, ds', pr.guard c :: gs)
      | [] => dbgTrace "out of decisions" fun _ => none
  | .instr gi => match pureExecStmt block k.ps pr (.instr gi) with
    | some r => some ({ r with regs := mapRegs k.rw r.regs }, ds, [])
    | none => dbgTrace s!"FAIL at site {gi.site}" fun _ => none
  | s => match pureExecStmt block k.ps pr s with
    | some r => some (r, ds, [])
    | none => dbgTrace "FAIL" fun _ => none

instance : Inhabited PureExecResult := ⟨⟨{}, [], [], [], [], false⟩⟩

def rp {α} [Repr α] (x : α) : String := ((repr x).pretty 10000).replace "\n" " "

/-- Adds `t` and its subterms to the table of distinct terms; returns the table and `t`'s index. -/
partial def dag (tbl : Array (SymTerm × String)) (t : SymTerm) : Array (SymTerm × String) × Nat :=
  match tbl.findIdx? (fun p => p.1 == t) with
  | some i => (tbl, i)
  | none =>
    let (tbl, desc) := match t with
      | .const z => (tbl, s!".const ({z})")
      | .var v => (tbl, s!".var ({rp v})")
      | .app1 f a => let (tb, ia) := dag tbl a; (tb, s!".app1 ({rp f}) n{ia}")
      | .app2 f a b => let (tb, ia) := dag tbl a; let (tb, ib) := dag tb b; (tb, s!".app2 ({rp f}) n{ia} n{ib}")
      | .app3 f a b c => let (tb, ia) := dag tbl a; let (tb, ib) := dag tb b; let (tb, ic) := dag tb c; (tb, s!".app3 ({rp f}) n{ia} n{ib} n{ic}")
      | .unknown => (tbl, ".unknown")
    (tbl.push (t, desc), tbl.size)

/-- The addresses and guards first, then every term, so that address terms get the low numbers. -/
def addrTerms (r : PureExecResult) : List SymTerm :=
  r.writes.map (·.addr) ++ r.writes.map (·.guard) ++ r.stvBases.map (·.addr) ++ r.reads.map (·.addr)
def recTerms (r : PureExecResult) : List SymTerm :=
  r.writes.flatMap (fun w => [w.guard, w.addr, w.val]) ++ r.reads.flatMap (fun x => [x.guard, x.addr]) ++
    r.stvBases.map (·.addr) ++ r.iteGuards

/-- The node definitions, then each path's records by node name. -/
def emit (k : Kernel) : String := Id.run do
  let path (ds : List Bool) : PureExecResult × List SymTerm :=
    ((trace k ds initPureRegs0 k.body).map fun r => (r.1, r.2.2)).getD (default, [])
  let vec := path (List.replicate k.vec false)
  let tail (m : Nat) := path ([false, true] ++ List.replicate m false ++ List.replicate (k.lanes - m) true)
  let tails := (List.range k.tails).map fun m => (s!"tail{m}", tail m)
  let addrs (r : PureExecResult) : List SymTerm :=
    r.writes.map (·.addr) ++ r.writes.map (·.guard) ++ r.reads.map (·.addr)
  let terms := vec.2 ++ addrTerms vec.1 ++ tails.flatMap (fun t => t.2.2 ++ addrs t.2.1) ++
    vec.2 ++ recTerms vec.1 ++ tails.flatMap (fun t => t.2.2 ++ recTerms t.2.1)
  let tbl := terms.foldl (fun tb t => (dag tb t).1) #[]
  let idOf (t : SymTerm) : String := match tbl.findIdx? (fun p => p.1 == t) with
    | some i => s!"n{i}" | none => "MISSING"
  let sep := String.intercalate ", "
  let record (name : String) (r : PureExecResult) : String :=
    let ws := r.writes.map fun w => s!"⟨{idOf w.guard}, {idOf w.addr}, {rp w.width}, {idOf w.val}⟩"
    let rs := r.reads.map fun x => s!"⟨{idOf x.guard}, {idOf x.addr}, {rp x.width}⟩"
    let bs := r.stvBases.map fun b => s!"⟨{idOf b.addr}, {rp b.width}, {b.len}⟩"
    s!"def {name}W : List SymGlobalWrite := [{sep ws}]\ndef {name}R : List SymGlobalRead := [{sep rs}]\ndef {name}B : List SymStvBase := [{sep bs}]\ndef {name}G : List SymTerm := [{sep (r.iteGuards.map idOf)}]\ndef {name}X : Bool := {r.mayExit}"
  let defs := (List.range tbl.size).map fun i => s!"def n{i} : SymTerm := {tbl[i]!.2}"
  let recs := (("vec", vec) :: tails).flatMap fun (n, r, gs) =>
    [record n r, s!"-- {n} guards {gs.map idOf}"]
  return String.intercalate "\n" (defs ++ recs ++ [record "exit" (path [true]).1])

end Sol.EmitNodes

def main (args : List String) : IO UInt32 := do
  for a in args do
    match Sol.EmitNodes.kernels.lookup a with
    | some k => IO.println (Sol.EmitNodes.emit k)
    | none => IO.eprintln s!"no kernel {a}; known: {Sol.EmitNodes.kernels.map (·.1)}"; return 1
  return 0
