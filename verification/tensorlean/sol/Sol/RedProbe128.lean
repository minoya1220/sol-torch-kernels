import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.Conc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! Probe of the fp32 row sum with a 128-lane team per row (shared memory and a barrier between the
two warp reductions). Diagnostic only. -/
namespace Sol.RedProbe128
def body : Stmt := stmt_of% (include_str "rowsum_f32_tx128.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true), (28, .w32, true)]
def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096
  | 8, .w64 => some 65536
  | 16, .w32 => some 2
  | 20, .w32 => some 1024
  | 24, .w32 => some 1
  | 28, .w32 => some 1024
  | _, _ => none
def ceL : Var → Option ℤ
  | .param off w => pval off w
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 0
  | .sreg .ctaidZ => some 0
  | .sreg .nctaidX => some 1
  | .sreg .nctaidY => some 1
  | .sreg .nctaidZ => some 1
  | .warpValue 7 0 0 => some 0
  | _ => none
def ceT (t : Nat) : Var → Option ℤ
  | .tid => some t
  | v => ceL v
def decOf (t : Nat) (g : SymTerm) : Option Bool :=
  match g.eval (ceT t) with
  | some 1 => some true
  | some 0 => some false
  | _ => none
partial def shape : Stmt → String
  | .skip => "skip" | .instr g => s!"I{g.site}" | .seq a b => s!"{shape a}; {shape b}"
  | .ite _ a b => s!"if({shape a} | {shape b})" | .doWhile b _ => s!"do({shape b})"
#eval (shape body).length
partial def rec (t : Nat) (pr : PureRegs) : Stmt → Option (PureRegs × List String)
  | .skip => some (pr, [])
  | .instr gi =>
    let rm := fun r : PureRegs => mapRegs (Sol.concTerm (ceT t)) r
    match gi.instr, gi.guard with
    | .shfl m d none a b _ _, none =>
      some (rm (pr.set B32 d.idx (.var (.warpValue gi.site 0 0))), [s!"shfl site {gi.site}"])
    | .ld .shared _ .w32 d a, none =>
      some (rm (pr.set B32 d.idx (.var (.warpValue gi.site 2 0))), [s!"ldsh site {gi.site} addr {repr ((Sol.concTerm (ceT t) (pr.addr a)).eval (ceT t))}"])
    | .st .shared _ .w32 a v, none =>
      some (pr, [s!"stsh site {gi.site} addr {repr ((Sol.concTerm (ceT t) (pr.addr a)).eval (ceT t))}"])
    | .bar true _ _, none => some (pr, [s!"bar site {gi.site}"])
    | _, _ => match pureExecStmtD { packD := true } block ps pr (.instr gi) with
      | some r => some (rm r.regs, if r.writes.isEmpty then [] else [s!"st.global site {gi.site}"])
      | none => some (pr, [s!"FAIL {gi.site}"])
  | .seq a b => do
    let (p1, l1) ← rec t pr a
    let (p2, l2) ← rec t p1 b
    some (p2, l1 ++ l2)
  | .ite c a b => match decOf t (Sol.concTerm (ceT t) (pr.guard c)) with
    | some true => rec t pr a
    | some false => rec t pr b
    | none => some (pr, ["UNDECIDED ite"])
  | .doWhile b c => do
    let (p1, l1) ← rec t pr b
    match decOf t (Sol.concTerm (ceT t) (p1.guard c)) with
    | some false => some (p1, l1 ++ ["loop exits"])
    | some true => some (p1, l1 ++ ["LOOP AGAIN"])
    | none => some (p1, l1 ++ ["LOOP UNDECIDED"])
#eval IO.println ((rec 0 initPureRegs0 body).map (·.2))
#eval IO.println ((rec 1 initPureRegs0 body).map (·.2))
#eval IO.println ((rec 32 initPureRegs0 body).map (·.2))
#eval IO.println ((rec 160 initPureRegs0 body).map (·.2))
end Sol.RedProbe128
