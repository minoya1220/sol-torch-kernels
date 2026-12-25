import PtxSem.Symbolic.MetaTheory.GridSoundVal

/-! # Per-thread derivations with tensor-core collectives (tensor-core extension)

A copy of the fork's `SymStmt` judgment, `SymCont`, their one-step soundness and `toThreadSim`
(`PtxSem.Symbolic.MetaTheory.GridSoundVal`, section `StructuredBuilder`), extended for the
tensor-core path. It lives here so the fork's core files stay unchanged. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]


/-! ## Tensor-core values in the valuation

A tensor-core collective's results, and the operands the CTA proof needs, are values of the
valuation: `tcVar site role j n` is item `j` of kind `role` at the instruction `site` in its
occurrence `n`. The occurrence tells the iterations of a loop apart: at a site that `K` keys by a
register, it is that register's value there (a loop's counter); elsewhere it is 0. The kinds:
4 an `ldmatrix` result register, 5 its row address; 6 an `mma.sync` accumulator result, 7, 8, 9 its
A, B and C registers; 10, 11, 12 a `cp.async`'s shared address, global address and source size.
They use the fork's `.warpValue` variables with parts from 4 up per item, apart from the fork's
own parts 0 to 3. -/

/-- The valuation's variable for item `j` of kind `role` at `site`, occurrence `n`. -/
def tcVar (site role j n : Nat) : Var := .warpValue site (role + 16 * j + 256 * n) 0

/-- `n` is the occurrence of the instruction at `site` for registers `r`. -/
def OccIs (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (K : Nat → Option Nat) (site : Nat)
    (r : SymRegs) (n : Nat) : Prop :=
  match K site with
  | none => n = 0
  | some k => (r.get B32 k).evalVal envV M₀ = some (.int n)

/-- The instructions with tensor-core rules of their own. -/
def isTcI : Instr → Bool
  | .ldmatrix .. | .mmaSync .. | .cpAsync .. => true
  | _ => false

/-- Registers `ds` set to the valuation's items of kind `role` (in order). -/
def setTc (r : SymRegs) (site role n : Nat) (ds : List (Reg B32)) : SymRegs :=
  ds.zipIdx.foldl (fun r (d, j) => r.set B32 d.idx (.var (tcVar site role j n))) r

/-- Registers `ds` set to the items `f j`, in order (the results of a vector `ld.shared`). -/
def setVars (r : SymRegs) (f : Nat → Var) (ds : List (Reg B32)) : SymRegs :=
  ds.zipIdx.foldl (fun r (d, j) => r.set B32 d.idx (.var (f j))) r

/-- The items of a vector `ld.shared`'s elements (`GridSoundVal.ShLoadAt`). -/
def ldvVar (site : Nat) (j : Nat) : Var := .warpValue site 2 (2 + j)

/-- Compositional, syntax-directed value-level symbolic execution judgment for structured PTX
statements (`Stmt`), directly connecting single-step `StepSoundVal` lemmas (`stepGuarded_sound_val_of`,
`DescribesVal.merge`, `readsVal_guard`, `exec_global_frame`, `exec_st_global_val`,
`exec_stv_global_val`) to small-step `sexec` / `ThreadSim` execution.

The boolean `mayExit` tracks whether the statement may execute `.ret`; `seq` and `SymContT.cons`
require that no enabled global write can follow a statement with `mayExit = true`. -/
inductive SymStmtT (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) (K : Nat → Option Nat) : SymRegs → Stmt → SymRegs → List SymGlobalWrite → Bool → Prop where
  /-- `Stmt.skip`: no register or global-memory change, no writes. -/
  | skip (r : SymRegs) :
      SymStmtT L tid envV M₀ R_env K r .skip r [] false
  /-- Guarded non-global-store, non-`bra`, non-`ret` instruction backed by single-step value
  soundness (`StepSoundVal`). -/
  | instr_pure {r r' : SymRegs} {gi : GInstr}
      (hnbra : ∀ tgt, gi.instr ≠ .bra tgt)
      (hnshfl : ∀ mode d p a b c m, gi.instr ≠ .shfl mode d p a b c m)
      (hnbar : ∀ sy a b, gi.instr ≠ .bar sy a b)
      (hnstsh : ∀ t w a v, gi.instr ≠ .st .shared t w a v)
      (hnldsh : ∀ t d a, gi.instr ≠ .ld .shared t .w32 d a)
      (hntc : isTcI gi.instr = false)
      (hng : gi.instr.mayWriteGlobal = false)
      (hbase_eq : r'.base = r.base)
      (hstep : ∀ (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        r.DescribesVal envV M₀ th.regs →
        r.BaseReadsVal envV M₀ th →
        th.status = .running →
        (∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r) →
        execG L tid gi th sh = .next th' sh' →
        r'.DescribesVal envV M₀ th'.regs ∧ th'.status ≠ .exited) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r' [] false
  /-- Unguarded `shfl.sync` with no predicate output (fork addition). Its destination afterwards
  holds the lane's incoming warp value `.warpValue gi.site 0 0`, and its source operand's term
  evaluates to the lane's outgoing warp value `.warpValue gi.site 1 0`. No thread step runs a
  shuffle (`exec` blocks at it); the warp step that does is checked by `CTAAuxSound.warp_sound`,
  where the kernel's valuation must make each lane's incoming value its partner's outgoing one. -/
  | instr_shfl {r : SymRegs} {gi : GInstr} {mode : ShflMode} {d : Reg B32} {a b c m : Operand B32}
      (hgi : gi.instr = .shfl mode d none a b c m)
      (hguard : gi.guard = none)
      (hsrc : (r.opnd a).evalVal envV M₀ = envV (.warpValue gi.site 1 0)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) (r.set B32 d.idx (.var (.warpValue gi.site 0 0))) [] false
  /-- Unguarded 32-bit `ld.shared` (fork addition). Its destination afterwards holds the thread's
  incoming shared value `.warpValue gi.site 2 0`, and `.warpValue gi.site 2 1` holds its address.
  That the loaded value reads as the incoming one is `ShLoadAt`, which the CTA proof supplies. -/
  | instr_ldsh {r : SymRegs} {gi : GInstr} {t : ITy} {d : Reg B32} {a : Address Space.shared.addrTy}
      (hgi : gi.instr = .ld .shared t .w32 d a)
      (hguard : gi.guard = none)
      (haddr : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue gi.site 2 1) = some (.int p)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) (r.set B32 d.idx (.var (.warpValue gi.site 2 0))) [] false
  /-- Unguarded 32-bit `st.shared` (fork addition): no register change and no global write. The
  stored operand's term evaluates to the thread's outgoing shared value `.warpValue gi.site 3 0`, and
  `.warpValue gi.site 3 1` holds the address; the CTA proof uses both. -/
  | instr_stsh {r : SymRegs} {gi : GInstr} {t : ITy} {a : Address Space.shared.addrTy} {v : Operand B32}
      (hgi : gi.instr = .st .shared t .w32 a v)
      (hguard : gi.guard = none)
      (haddr : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue gi.site 3 1) = some (.int p))
      (hval : (r.opnd v).evalVal envV M₀ = envV (.warpValue gi.site 3 0)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] false
  /-- Unguarded vector `ld.shared` into 32-bit registers (tensor-core extension, for a GEMM's
  epilogue). Element `j`'s register afterwards holds the incoming shared value `ldvVar gi.site j`
  (`ShLoadAt`'s vector clause, which the CTA proof supplies), and `.warpValue gi.site 2 1` holds the
  address. -/
  | instr_ldvsh {r : SymRegs} {gi : GInstr} {t : ITy} {ds : List (Reg B32)} {a : Address Space.shared.addrTy}
      (hgi : gi.instr = .ldv .shared t .w32 ds a)
      (hguard : gi.guard = none)
      (haddr : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue gi.site 2 1) = some (.int p)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) (setVars r (ldvVar gi.site) ds) [] false
  /-- Unguarded `st.shared` of any width (tensor-core extension): no register change; the stored
  operand's term evaluates to `.warpValue gi.site 3 0` and `.warpValue gi.site 3 1` holds the
  address, as for `instr_stsh`. -/
  | instr_stshw {r : SymRegs} {gi : GInstr} {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
      {v : Operand (.bits w)}
      (hgi : gi.instr = .st .shared t w a v)
      (hguard : gi.guard = none)
      (haddr : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue gi.site 3 1) = some (.int p))
      (hval : (r.opnd v).evalVal envV M₀ = envV (.warpValue gi.site 3 0)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] false
  /-- Unguarded `bar.sync` (fork addition): no register change and no global write. No thread step
  runs it (`exec` blocks); the warp step does, checked by `CTAAuxSound.warp_sound`. -/
  | instr_bar {r : SymRegs} {gi : GInstr} {a : Operand B32} {b : Option (Operand B32)}
      (hgi : gi.instr = .bar true a b)
      (hguard : gi.guard = none) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] false
  /-- Unguarded `ldmatrix` (tensor-core extension). Its result registers afterwards hold the
  valuation's items of kind 4 for this occurrence, and its row address is item 5. No thread step
  runs it; the warp step that does is checked by the CTA proof, where the valuation must give each
  lane the rows other lanes address. -/
  | instr_ldm {r : SymRegs} {gi : GInstr} {tr : Bool} {ds : List (Reg B32)} {a : Address B32} {n : Nat}
      (hgi : gi.instr = .ldmatrix tr ds a)
      (hguard : gi.guard = none)
      (hocc : OccIs envV M₀ K gi.site r n)
      (haddr : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? a = some p → envV (tcVar gi.site 5 0 n) = some (.int p)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) (setTc r gi.site 4 n ds) [] false
  /-- Unguarded `mma.sync` (tensor-core extension). Its accumulators afterwards hold the valuation's
  items of kind 6 for this occurrence; its A, B and C registers' terms evaluate to items 7, 8 and 9.
  The warp step is checked by the CTA proof. -/
  | instr_mma {r : SymRegs} {gi : GInstr} {sh : MmaShape} {ty : WgElem} {d a b c : List (Reg B32)}
      {f : Bool} {n : Nat}
      (hgi : gi.instr = .mmaSync sh ty d a b c f)
      (hguard : gi.guard = none)
      (hocc : OccIs envV M₀ K gi.site r n)
      (ha : ∀ j (x : Reg B32), a[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar gi.site 7 j n))
      (hb : ∀ j (x : Reg B32), b[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar gi.site 8 j n))
      (hc : ∀ j (x : Reg B32), c[j]? = some x → (r.get B32 x.idx).evalVal envV M₀ = envV (tcVar gi.site 9 j n)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) (setTc r gi.site 6 n d) [] false
  /-- Unguarded `cp.async` (tensor-core extension): no register change and no global write. Its shared
  and global addresses and its source size are the valuation's items 10, 11 and 12 for this
  occurrence; the CTA proof follows the copy it starts. The 16-bit cells it reads from global
  memory are in the thread's read footprint (`hfoot`), so the grid invariant keeps them at the
  launch's data until the copy completes. -/
  | instr_cpa {r : SymRegs} {gi : GInstr} {d : Address B32} {s : Address B64} {size : Nat}
      {o : Operand B32} {n : Nat}
      (hgi : gi.instr = .cpAsync d s size (some o))
      (hguard : gi.guard = none)
      (hocc : OccIs envV M₀ K gi.site r n)
      (hdst : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? d = some p → envV (tcVar gi.site 10 0 n) = some (.int p))
      (hsrc : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? s = some p → envV (tcVar gi.site 11 0 n) = some (.int p))
      (hsz : (r.opnd o).evalVal envV M₀ = envV (tcVar gi.site 12 0 n))
      (hfoot : ∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? s = some p → p % 16 = 0 → ∀ z : ℤ, (r.opnd o).evalVal envV M₀ = some (.int z) →
        ∀ j, 2 * j + 2 ≤ z.toNat → R_env (p + 2 * j) .w16) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] false
  /-- Guarded `.ret` instruction (`mayExit = true`). -/
  | instr_ret {r : SymRegs} {gi : GInstr}
      (hret : gi.instr = .ret) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r [] true
  /-- Guarded scalar global/generic store `.st sp t w a v` (with `w = t.width`): emits one
  symbolic global write event `⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩`. -/
  | instr_st {r : SymRegs} {gi : GInstr} {sp : Space} {t : ITy} {w : Width}
      {a : Address sp.addrTy} {v : Operand (.bits w)}
      (hgi : gi.instr = .st sp t w a v)
      (hsp : sp = .global ∨ sp = .generic)
      (hweq : w = t.width)
      (hguardDef : ∀ rf : RegFile 𝕜, r.DescribesVal envV M₀ rf →
        ∃ b : Bool, (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (haddr : ∀ (th : Thread 𝕜) (p : Nat),
        r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? sp a = some p → (r.addr a).evalVal envV M₀ = some (.int p)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r
        [⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩] false
  /-- Guarded byte store of a 16-bit register (fork addition): `.st sp t .w16 a v` with an 8-bit
  `t`. The write's value is the register's low byte, `trunc8Fn` of its term. -/
  | instr_st8 {r : SymRegs} {gi : GInstr} {sp : Space} {t : ITy}
      {a : Address sp.addrTy} {v : Operand (.bits .w16)}
      (hgi : gi.instr = .st sp t .w16 a v)
      (hsp : sp = .global ∨ sp = .generic)
      (ht : t.width = .w8)
      (hguardDef : ∀ rf : RegFile 𝕜, r.DescribesVal envV M₀ rf →
        ∃ b : Bool, (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (haddr : ∀ (th : Thread 𝕜) (p : Nat),
        r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? sp a = some p → (r.addr a).evalVal envV M₀ = some (.int p)) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r
        [⟨gInstrGuardTerm r gi, r.addr a, .w8, .app1 trunc8Fn (r.opnd v)⟩] false
  /-- Guarded vector global/generic store `.stv sp t w a vs` (with `w = t.width`): emits one
  symbolic global write event per vector element. -/
  | instr_stv {r : SymRegs} {gi : GInstr} {sp : Space} {t : ITy} {w : Width}
      {a : Address sp.addrTy} {vs : List (Operand (.bits w))}
      (hgi : gi.instr = .stv sp t w a vs)
      (hsp : sp = .global ∨ sp = .generic)
      (hweq : w = t.width)
      (hguardDef : ∀ rf : RegFile 𝕜, r.DescribesVal envV M₀ rf →
        ∃ b : Bool, (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (haddr : ∀ (th : Thread 𝕜) (p : Nat),
        r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? sp a = some p → ∀ j < vs.length,
        (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some (.int (p + j * t.width.bytes))) :
      SymStmtT L tid envV M₀ R_env K r (.instr gi) r
        (vs.zipIdx.map fun (v, j) => ⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩) false
  /-- Sequential composition `Stmt.seq`. -/
  | seq {r₀ r₁ r₂ : SymRegs} {s₁ s₂ : Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e₁ e₂ : Bool}
      (hexit : e₁ = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a) :
      SymStmtT L tid envV M₀ R_env K r₀ s₁ r₁ ws₁ e₁ →
      SymStmtT L tid envV M₀ R_env K r₁ s₂ r₂ ws₂ e₂ →
      SymStmtT L tid envV M₀ R_env K r₀ (.seq s₁ s₂) r₂ (ws₁ ++ ws₂) (e₁ || e₂)
  /-- Conditional `Stmt.ite` when the guard is symbolically known true (`= some (.int 1)`). -/
  | ite_true {r₀ r₁ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (htrue : (r₀.guard c).evalVal envV M₀ = some (.int 1)) :
      SymStmtT L tid envV M₀ R_env K r₀ s₁ r₁ ws e →
      SymStmtT L tid envV M₀ R_env K r₀ (.ite c s₁ s₂) r₁ ws e
  /-- Conditional `Stmt.ite` when the guard is symbolically known false (`= some (.int 0)`). -/
  | ite_false {r₀ r₁ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (hfalse : (r₀.guard c).evalVal envV M₀ = some (.int 0)) :
      SymStmtT L tid envV M₀ R_env K r₀ s₂ r₁ ws e →
      SymStmtT L tid envV M₀ R_env K r₀ (.ite c s₁ s₂) r₁ ws e
  /-- Conditional `Stmt.ite` with full symbolic `SymRegs.merge` across both branches (using
  `StepSoundVal.DescribesVal.merge`). -/
  | ite_merge {r₀ r₁ r₂ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e₁ e₂ : Bool}
      (hbase₁ : r₁.base = r₀.base)
      (hbase₂ : r₂.base = r₀.base)
      (hguardDef : ∀ rf : RegFile 𝕜, r₀.DescribesVal envV M₀ rf →
        ∃ b : Bool, (r₀.guard c).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (hdis₁ : (r₀.guard c).evalVal envV M₀ = some (.int 0) →
        ∀ sw ∈ ws₁, ∀ a, ¬ sw.RunsAt envV M₀ a)
      (hdis₂ : (r₀.guard c).evalVal envV M₀ = some (.int 1) →
        ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a)
      (hfast : ∀ (rf : RegFile 𝕜) τ k d,
        (((r₀.guard c).evalVal envV M₀ = some (.int 1) ∧ r₁.DescribesVal envV M₀ rf) ∨
         ((r₀.guard c).evalVal envV M₀ = some (.int 0) ∧ r₂.DescribesVal envV M₀ rf)) →
        (SymTerm.fastDivOf? (r₀.guard c) (r₁.get τ k) (r₂.get τ k) <|>
         SymTerm.fastRemOf? (r₀.guard c) (r₁.get τ k) (r₂.get τ k)) = some d →
        ReadsVal envV M₀ τ d (rf.get ⟨k⟩)) :
      SymStmtT L tid envV M₀ R_env K r₀ s₁ r₁ ws₁ e₁ →
      SymStmtT L tid envV M₀ R_env K r₀ s₂ r₂ ws₂ e₂ →
      SymStmtT L tid envV M₀ R_env K r₀ (.ite c s₁ s₂) (SymRegs.merge (r₀.guard c) r₁ r₂) (ws₁ ++ ws₂) (e₁ || e₂)
  /-- Last iteration of `Stmt.doWhile b c`: runs `b` once (`e = false`), after which `c` is false
  and the loop exits via `.skip`. -/
  | doWhile_base {r₀ r₁ : SymRegs} {b : Stmt} {c : Guard} {ws : List SymGlobalWrite}
      (hfalse : (r₁.guard c).evalVal envV M₀ = some (.int 0)) :
      SymStmtT L tid envV M₀ R_env K r₀ b r₁ ws false →
      SymStmtT L tid envV M₀ R_env K r₀ (.doWhile b c) r₁ ws false
  /-- Inductive iteration of `Stmt.doWhile b c`: runs `b` once (`e = false`), after which `c` is
  true, then continues the remaining iterations of `.doWhile b c`. -/
  | doWhile_step {r₀ r₁ r₂ : SymRegs} {b : Stmt} {c : Guard} {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
      (htrue : (r₁.guard c).evalVal envV M₀ = some (.int 1)) :
      SymStmtT L tid envV M₀ R_env K r₀ b r₁ ws₁ false →
      SymStmtT L tid envV M₀ R_env K r₁ (.doWhile b c) r₂ ws₂ e →
      SymStmtT L tid envV M₀ R_env K r₀ (.doWhile b c) r₂ (ws₁ ++ ws₂) e
  /-- Consequence / post-condition weakening rule (used by `ite_merge` via `DescribesVal.merge`). -/
  | weaken {r₀ r₁ r₁' : SymRegs} {s : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (hbase : r₁'.base = r₁.base)
      (hpost : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf) :
      SymStmtT L tid envV M₀ R_env K r₀ s r₁ ws e →
      SymStmtT L tid envV M₀ R_env K r₀ s r₁' ws e

/-- Typed symbolic continuation stack matching `SThread.cont : List Stmt` 1-to-1. -/
inductive SymContT (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) (K : Nat → Option Nat) : SymRegs → List Stmt → SymRegs → List SymGlobalWrite → Prop where
  | nil (r : SymRegs) : SymContT L tid envV M₀ R_env K r [] r []
  | cons {r₀ r₁ r₂ : SymRegs} {s : Stmt} {k : List Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
      (hexit : e = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a) :
      SymStmtT L tid envV M₀ R_env K r₀ s r₁ ws₁ e →
      SymContT L tid envV M₀ R_env K r₁ k r₂ ws₂ →
      SymContT L tid envV M₀ R_env K r₀ (s :: k) r₂ (ws₁ ++ ws₂)

/-- Helper: weakening the entry `SymRegs` of a `SymContT` is pushed into its head statement, or if
`k = []` simply transfers the post-register relation. Here we only need `SymContT.weakenPre` when
the weakening comes from `SymStmtT.weaken`! Actually, `SymStmtT.weaken` needs `SymContT` to step
through `hs` directly — wait: `hs` outputs `r₁` and `hk` expects `r₁'`, so a 1-step reduction on
`SymStmtT.weaken` needs `SymContT.weakenEntry`! Let's prove `SymContT.weakenEntry` cleanly:
simply push `weaken` onto the LAST statement before `hk` — or EVEN BETTER, put `weakenEntry`
directly on `SymContT` (`SymContT.weaken`)! Let's check: putting `weaken` on `SymStmtT` alone works
immediately if `ih` takes ANY post-register predicate `hpost : ∀ rf, r₁.DescribesVal → r₁'.DescribesVal`!
Even simpler: `SymContT.cast` constructor! Look how clean 1 constructor on `SymContT` is! -/
theorem SymContT.weakenHead {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r₀ r₁ r₁' r₂ : SymRegs} {s : Stmt} {k : List Stmt}
    {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
    (hbase : r₁'.base = r₁.base)
    (hpost : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf)
    (hexit : e = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a)
    (hs : SymStmtT L tid envV M₀ R_env K r₀ s r₁ ws₁ e)
    (hk : SymContT L tid envV M₀ R_env K r₁' k r₂ ws₂) :
    SymContT L tid envV M₀ R_env K r₀ (s :: k) r₂ (ws₁ ++ ws₂) :=
  SymContT.cons hexit (SymStmtT.weaken hbase hpost hs) hk

/-- Helper: `sexec` on `.instr gi :: k` returning `.next` reduces directly to `execG`. -/
private theorem exec_shfl_ne_next {L : Launch 𝕜} {tid : Nat} {mode : ShflMode} {d : Reg B32}
    {p : Option (Reg .pred)} {a b c m : Operand B32} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.shfl mode d p a b c m) th sh = .next th' sh') : False := by
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  (repeat' split at h) <;> cases h

private theorem exec_bar_ne_next {L : Launch 𝕜} {tid : Nat} {sy : Bool} {a : Operand B32}
    {b : Option (Operand B32)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.bar sy a b) th sh = .next th' sh') : False := by
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  (repeat' split at h) <;> cases h

private theorem exec_ldm_ne_next {L : Launch 𝕜} {tid : Nat} {tr : Bool} {ds : List (Reg B32)}
    {a : Address B32} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.ldmatrix tr ds a) th sh = .next th' sh') : False := by
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  (repeat' split at h) <;> cases h

private theorem exec_mma_ne_next {L : Launch 𝕜} {tid : Nat} {sp : MmaShape} {ty : WgElem}
    {d a b c : List (Reg B32)} {f : Bool} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.mmaSync sp ty d a b c f) th sh = .next th' sh') : False := by
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  (repeat' split at h) <;> cases h

/-- A `cp.async` step changes no register, no status and no global memory. -/
theorem exec_cpa_next {L : Launch 𝕜} {tid : Nat} {d : Address B32} {s : Address B64} {size : Nat}
    {o : Option (Operand B32)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.cpAsync d s size o) th sh = .next th' sh') :
    th'.regs = th.regs ∧ th'.status = th.status ∧ sh'.global = sh.global := by
  simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  (repeat' split at h) <;> (try (cases h; done))
  all_goals (injection h with h1 h2; subst h1; subst h2; exact ⟨rfl, rfl, rfl⟩)

theorem exec_ldsh_next {L : Launch 𝕜} {tid : Nat} {t : ITy} {d : Reg B32}
    {a : Address Space.shared.addrTy} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.ld .shared t .w32 d a) th sh = .next th' sh') :
    ∃ p q v v', th.addrIn? .shared a = some p ∧ L.placeOf tid .shared p t.width.bytes = some q ∧
      sh.shared.load q t.width = some v ∧ t.widen .w32 v = some v' ∧ th' = (th.set d v').next ∧ sh' = sh := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p t.width.bytes with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hv : sh.shared.load q t.width with
      | none =>
        simp [exec, hp, hq, hv, withSome, Launch.read, Launch.spaceAt] at h
        split_ifs at h
      | some v =>
        cases hw : t.widen .w32 v with
        | none =>
          simp [exec, hp, hq, hv, hw, withSome, Launch.read, Launch.spaceAt] at h
          split_ifs at h
        | some v' =>
          simp [exec, hp, hq, hv, hw, withSome, Launch.read, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p, q, v, v', rfl, hq, hv, hw, rfl, rfl⟩

theorem exec_stsh_next {L : Launch 𝕜} {tid : Nat} {t : ITy} {a : Address Space.shared.addrTy}
    {v : Operand B32} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.st .shared t .w32 a v) th sh = .next th' sh') :
    th'.regs = th.regs ∧ sh'.global = sh.global := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p t.width.bytes with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hx : Val.chop Width.w32 t.width (th.eval v) with
      | none =>
        simp [exec, hp, hq, hx, withSome, Launch.spaceAt] at h
        split_ifs at h
      | some x =>
        cases hw : sh.write .shared q t.width x with
        | none =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
        | some sh2 =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, ?_⟩
          simp only [CTAShared.write, CTAShared.store, Option.some.injEq] at hw
          subst hw; rfl

theorem exec_stshw_next {L : Launch 𝕜} {tid : Nat} {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
    {v : Operand (.bits w)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.st .shared t w a v) th sh = .next th' sh') :
    th'.regs = th.regs ∧ sh'.global = sh.global := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p t.width.bytes with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hx : Val.chop w t.width (th.eval v) with
      | none =>
        simp [exec, hp, hq, hx, withSome, Launch.spaceAt] at h
        split_ifs at h
      | some x =>
        cases hw : sh.write .shared q t.width x with
        | none =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
        | some sh2 =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, ?_⟩
          simp only [CTAShared.write, CTAShared.store, Option.some.injEq] at hw
          subst hw; rfl

private theorem mapM_forall₂' {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ws : List β), l.mapM f = some ws → List.Forall₂ (fun a b => f a = some b) l ws
  | [], ws, h => by simp at h; subst h; exact .nil
  | a :: l, ws, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      dsimp only at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        exact .cons ha (mapM_forall₂' f l bs hl)

theorem exec_ldvsh_next {L : Launch 𝕜} {tid : Nat} {t : ITy} {ds : List (Reg B32)}
    {a : Address Space.shared.addrTy} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.ldv .shared t .w32 ds a) th sh = .next th' sh') :
    ∃ p q vs vs', th.addrIn? .shared a = some p ∧ L.placeOf tid .shared p (ds.length * t.width.bytes) = some q ∧
      List.Forall₂ (fun j v => sh.shared.load (q + j * t.width.bytes) t.width = some v) (List.range ds.length) vs ∧
      List.Forall₂ (fun v v' => t.widen .w32 v = some v') vs vs' ∧
      th' = ((ds.zip vs').foldl (fun th (r, v) => th.set r v) th).next ∧ sh' = sh := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p (ds.length * t.width.bytes) with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hvs : (List.range ds.length).mapM (fun i => sh.shared.load (q + i * t.width.bytes) t.width) with
      | none =>
        simp [exec, hp, hq, hvs, withSome, Launch.read, Launch.spaceAt] at h
        split_ifs at h
      | some vs =>
        cases hvs' : vs.mapM (t.widen .w32) with
        | none =>
          simp [exec, hp, hq, hvs, hvs', withSome, Launch.read, Launch.spaceAt] at h
          split_ifs at h
        | some vs' =>
          simp [exec, hp, hq, hvs, hvs', withSome, Launch.read, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p, q, vs, vs', rfl, hq, mapM_forall₂' _ _ _ hvs, mapM_forall₂' _ _ _ hvs', rfl, rfl⟩

private theorem thread_fold_regs (ds : List (Reg B32)) (vs : List (Val 𝕜)) :
    ∀ th : Thread 𝕜, ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th) =
      { th with regs := (ds.zip vs).foldl (fun rf (d, v) => rf.set d v) th.regs } := by
  induction ds generalizing vs with
  | nil => intro th; rfl
  | cons d ds ih =>
    intro th
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih vs]; rfl

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (j : Nat) b, l₂[j]? = some b →
      ∃ a, l₁[j]? = some a ∧ R a b
  | _, _, .nil, j, b, h => by simp at h
  | _, _, .cons hab hrest, j, b, h => by
    cases j with
    | zero => simp at h; subst h; exact ⟨_, rfl, hab⟩
    | succ j => simpa using forall₂_getElem? hrest j b (by simpa using h)

theorem describes_setVars_gen {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (f : Nat → Var) :
    ∀ (ds : List (Reg B32)) (vs : List (Val 𝕜)) (k : Nat) (r : SymRegs) (rf : RegFile 𝕜),
      vs.length = ds.length → r.DescribesVal envV M₀ rf →
      (∀ j v, vs[j]? = some v → ∀ u, envV (f (j + k)) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32) →
      ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (f j))) r).DescribesVal
        envV M₀ ((ds.zip vs).foldl (fun rf (d, v) => rf.set d v) rf)
  | [], _, _, _, _, _, hr, _ => by simpa using hr
  | d :: ds, [], _, _, _, hlen, _, _ => by simp at hlen
  | d :: ds, v :: vs, k, r, rf, hlen, hr, hv => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    have h1 : (r.set B32 d.idx (.var (f k))).DescribesVal envV M₀ (rf.set d v) :=
      hr.set d (readsValBits_of_app1_eq (w := .w32) (x := .var (f k)) (v := v)
        (fun u hu => hv 0 v rfl u (by simpa [SymTerm.evalVal] using hu)) (fun _ => ⟨rfl, rfl, rfl⟩)
        (fun h => by cases h) (fun h => by cases h))
    exact describes_setVars_gen f ds vs (k + 1) _ _ (by simpa using hlen) h1
      (fun j v' hj u hu => hv (j + 1) v' (by simpa using hj) u (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hu))

theorem setVars_base_gen (f : Nat → Var) :
    ∀ (ds : List (Reg B32)) (k : Nat) (r : SymRegs),
      ((ds.zipIdx k).foldl (fun r (d, j) => r.set B32 d.idx (.var (f j))) r).base = r.base
  | [], _, _ => rfl
  | d :: ds, k, r => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [setVars_base_gen f ds (k + 1)]; rfl

private theorem sexec_instr_next {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {k : List Stmt}
    {th : Thread 𝕜} {st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : sexec L tid ⟨th, .instr gi :: k⟩ sh = some (.next st' sh')) :
    ∃ th1, execG L tid gi th sh = .next th1 sh' ∧ st' = ⟨th1, k⟩ := by
  simp only [sexec] at h
  split at h
  · cases h
  · cases hge : execG L tid gi th sh with
    | next th1 sh1 =>
      rw [hge] at h
      simp only [Option.some.injEq, SOutcome.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨th1, rfl, rfl⟩
    | block => rw [hge] at h; cases h
    | wrong _ => rw [hge] at h; cases h

/-- Helper: folding `ops` built by zipping `vs` with `xs` matches `exec_stv_global_val`'s foldl. -/
private theorem foldl_stv_ops_eq {gTerm aTerm : SymTerm} {t : ITy} {w : Width} {p : Nat} {r : SymRegs}
    (vs : List (Operand (.bits w))) (xs : List (Val 𝕜)) (hlen : xs.length = vs.length) (gm : Mem 𝕜) :
    ((vs.zipIdx.zip xs).map fun ((v, j), x) =>
      ((⟨gTerm, vecCellTerm aTerm t j, t.width, r.opnd v⟩ : SymGlobalWrite),
        p + j * t.width.bytes, t.width, x)).foldl
      (fun g (_, a, tw, x) => g.store a tw x) gm =
    ((List.range xs.length).zip xs).foldl
      (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) gm := by
  have hgen : ∀ (n : Nat) (vs : List (Operand (.bits w))) (xs : List (Val 𝕜)) (_ : xs.length = vs.length) (gm : Mem 𝕜),
      ((vs.zipIdx n |>.zip xs).map fun ((v, j), x) =>
        ((⟨gTerm, vecCellTerm aTerm t j, t.width, r.opnd v⟩ : SymGlobalWrite),
          p + j * t.width.bytes, t.width, x)).foldl
        (fun g (_, a, tw, x) => g.store a tw x) gm =
      (((List.range xs.length).map (· + n)).zip xs).foldl
        (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) gm := by
    intro n vs
    induction vs generalizing n with
    | nil =>
      intro xs hlen gm
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons v vs ih =>
      intro xs hlen gm
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.foldl_cons,
          List.length_cons, List.range_succ_eq_map, Nat.zero_add]
        have hmap : List.map (· + n) (List.map (· + 1) (List.range xs.length)) =
            List.map (· + (n + 1)) (List.range xs.length) := by
          rw [List.map_map]
          congr 1; funext k; dsimp only [Function.comp]; omega
        rw [hmap]
        exact ih (n + 1) xs (by simpa using hlen) _
  simpa using hgen 0 vs xs hlen gm

theorem guard_bool_eq_of_readsVal {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : SymTerm} {b p : Bool}
    (h : ReadsVal envV M₀ .pred t p) (hb : t.evalVal envV M₀ = some (.int (if b then 1 else 0))) :
    b = p := by
  have h1 := h (.int (if b then 1 else 0)) hb
  cases b <;> cases p <;> simp at h1 ⊢

/-- Core small-step soundness lemma for `SymStmtT`: taking ONE concrete `sexec` step on the head of
a `SymContT` produces a new `SymContT` preserving `DescribesVal`, `BaseReadsVal`, exact global-memory
updates, and completeness of enabled writes! -/
theorem sexec_step_symStmtT {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r₀ r₁ : SymRegs} {s : Stmt}
    {ws₁ : List SymGlobalWrite} {e : Bool}
    (hs : SymStmtT L tid envV M₀ R_env K r₀ s r₁ ws₁ e) :
    ∀ {r₁' r_end : SymRegs} {k : List Stmt} {ws_k : List SymGlobalWrite}
      {th : Thread 𝕜} {st' : SThread 𝕜} {sh sh' : CTAShared 𝕜},
      r₁'.base = r₁.base →
      (∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf) →
      SymContT L tid envV M₀ R_env K r₁' k r_end ws_k →
      (e = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a) →
      r₀.DescribesVal envV M₀ th.regs →
      r₀.BaseReadsVal envV M₀ th →
      th.status = .running →
      (∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r) →
      (∀ gi, s = .instr gi → ShLoadAt L tid envV gi th sh) →
      sexec L tid ⟨th, s :: k⟩ sh = some (.next st' sh') →
      ∃ (r' : SymRegs) (ws_rem' : List SymGlobalWrite)
        (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)),
        r'.DescribesVal envV M₀ st'.th.regs ∧
        r'.BaseReadsVal envV M₀ st'.th ∧
        (st'.th.status = .exited → ∀ sw ∈ ws_rem', ∀ a, ¬ sw.RunsAt envV M₀ a) ∧
        SymContT L tid envV M₀ R_env K r' st'.cont r_end ws_rem' ∧
        sh'.global = ops.foldl (fun g (_, a, w, v) => g.store a w v) sh.global ∧
        (∀ op ∈ ops, op.1 ∈ ws₁ ∧ WriteMatches envV M₀ op.1 op.2.1 op.2.2.1 op.2.2.2) ∧
        (∀ sw ∈ ws_rem', sw ∈ ws₁ ++ ws_k) ∧
        (∀ sw ∈ ws₁ ++ ws_k, ∀ a, sw.RunsAt envV M₀ a →
          (∃ a' w' v', (sw, a', w', v') ∈ ops) ∨ sw ∈ ws_rem') := by
  induction hs with
  | skip r =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    refine ⟨r₁', ws_k, [], hpost th.regs hr, baseReadsVal_congr hbase hbase_eq rfl,
      (fun hex => by simp [hstat] at hex), hk, rfl, by simp,
      fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
  | instr_shfl hgi hguard _ =>
    rename_i r gi mode d a b c m
    intro r₁' r_end k ws_k th st' sh sh' _ _ _ _ _ _ _ _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he; exact (exec_shfl_ne_next he).elim
    · rw [hguard] at hgf; cases hgf
  | @instr_ldsh r gi t d a hgi hguard _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he
      obtain ⟨p, q, v, v', hp, hq, hv, hw, rfl, rfl⟩ := exec_ldsh_next he
      have hsb := execG_sharedBase_eq hge
      have hst1 : th1.status = .running := by
        have := execG_status_eq (fun th2 sh2 he2 => by
          rw [hgi] at he2; obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := exec_ldsh_next he2; rfl) hge
        rw [this, hstat]
      have hread := (hsh gi rfl).1 t d a p q v v' hgi hp hq hv hw
      refine ⟨r₁', ws_k, [], hpost th1.regs ?_, baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex), hk, rfl, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
      rw [hregs]
      exact hr.set d (readsValBits_of_app1_eq (w := .w32) (x := .var (.warpValue gi.site 2 0)) (v := v')
        (fun u hu => hread u hu) (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h))
    · rw [hguard] at hgf; cases hgf
  | @instr_stsh r gi t a v hgi hguard _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he
      obtain ⟨hreg2, hglob⟩ := exec_stsh_next he
      have hsb := execG_sharedBase_eq hge
      have hst1 : th1.status = .running :=
        (execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge).trans hstat
      refine ⟨r₁', ws_k, [], hpost th1.regs (by rw [hregs, hreg2]; exact hr), baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex), hk, hglob, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
    · rw [hguard] at hgf; cases hgf
  | @instr_ldvsh r gi t ds a hgi hguard _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he
      obtain ⟨p, q, vs, vs', hp, hq, hld, hwd, rfl, rfl⟩ := exec_ldvsh_next he
      have hsb := execG_sharedBase_eq hge
      have hst1 : th1.status = .running := by
        have := execG_status_eq (fun th2 sh2 he2 => by
          rw [hgi] at he2
          obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := exec_ldvsh_next he2
          rw [thread_fold_regs]; rfl) hge
        rw [this, hstat]
      refine ⟨r₁', ws_k, [], hpost th1.regs ?_,
        baseReadsVal_congr hbase (hbase_eq.trans (setVars_base_gen _ ds 0 r)) hsb,
        (fun hex => by simp [hst1] at hex), hk, rfl, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
      rw [hregs, thread_fold_regs]
      have hl1 := hld.length_eq
      have hl2 := hwd.length_eq
      simp only [List.length_range] at hl1
      have := describes_setVars_gen (envV := envV) (M₀ := M₀) (ldvVar gi.site) ds vs' 0 r th.regs
        (by omega) hr (fun j v' hj u hu => by
          obtain ⟨v, hvj, hw⟩ := forall₂_getElem? hwd j v' hj
          obtain ⟨j', hj', hload⟩ := forall₂_getElem? hld j v hvj
          have hlt : j < ds.length := by
            have := (List.getElem?_eq_some_iff.mp hj').1; simpa using this
          have hjj : j' = j := by
            rw [List.getElem?_range hlt] at hj'; exact (Option.some.inj hj').symm
          subst hjj
          exact (hsh gi rfl).2 t ds a p q j' v v' hgi hp hq hlt hload hw u (by simpa [ldvVar] using hu))
      exact this
    · rw [hguard] at hgf; cases hgf
  | @instr_stshw r gi t w a v hgi hguard _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he
      obtain ⟨hreg2, hglob⟩ := exec_stshw_next he
      have hsb := execG_sharedBase_eq hge
      have hst1 : th1.status = .running :=
        (execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge).trans hstat
      refine ⟨r₁', ws_k, [], hpost th1.regs (by rw [hregs, hreg2]; exact hr), baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex), hk, hglob, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
    · rw [hguard] at hgf; cases hgf
  | @instr_bar r gi a b hgi hguard =>
    intro r₁' r_end k ws_k th st' sh sh' _ _ _ _ _ _ _ _ _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he; exact (exec_bar_ne_next he).elim
    · rw [hguard] at hgf; cases hgf
  | @instr_ldm r gi tr ds a n hgi hguard _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' _ _ _ _ _ _ _ _ _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he; exact (exec_ldm_ne_next he).elim
    · rw [hguard] at hgf; cases hgf
  | @instr_mma r gi sp ty d a b c f n hgi hguard _ _ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' _ _ _ _ _ _ _ _ _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he; exact (exec_mma_ne_next he).elim
    · rw [hguard] at hgf; cases hgf
  | @instr_cpa r gi d s size o n hgi hguard _ _ _ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    rcases execG_next_full hge with ⟨_, th'', he, hregs⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at he
      obtain ⟨hreg2, _, hglob⟩ := exec_cpa_next he
      have hsb := execG_sharedBase_eq hge
      have hst1 : th1.status = .running :=
        (execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact (exec_cpa_next he2).2.1) hge).trans hstat
      refine ⟨r₁', ws_k, [], hpost th1.regs (by rw [hregs, hreg2]; exact hr), baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex), hk, hglob, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
    · rw [hguard] at hgf; cases hgf
  | instr_pure hnbra _ _ _ _ _ hng hbase_i hstep_i =>
    rename_i r r' gi
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat hreads _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    obtain ⟨hr1, hne_exit⟩ := hstep_i th th1 sh sh' hr hbase hstat hreads hge
    have hglob : sh'.global = sh.global := by
      rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨_, _, rfl⟩
      · exact exec_global_frame hng he
      · rfl
    have hsb := execG_sharedBase_eq hge
    refine ⟨r₁', ws_k, [], hpost th1.regs hr1, baseReadsVal_congr hbase (hbase_eq.trans hbase_i) hsb,
      (fun hex => absurd hex hne_exit), hk, hglob, by simp, fun _ h => h,
      fun sw hsw _ _ => Or.inr hsw⟩
  | instr_ret hret =>
    rename_i r gi
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase _ _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have ⟨hregs, hglob⟩ : th1.regs = th.regs ∧ sh'.global = sh.global := by
      rcases execG_next_full hge with ⟨_, th'', he, hrg⟩ | ⟨_, hrg, rfl⟩
      · rw [hret] at he
        obtain ⟨hrg', _, rfl⟩ := exec_ret_effect he
        exact ⟨hrg.trans hrg', rfl⟩
      · exact ⟨hrg, rfl⟩
    refine ⟨r₁', ws_k, [], hpost th1.regs (hregs ▸ hr), baseReadsVal_congr hbase hbase_eq hsb,
      (fun _ => hexit rfl), hk, hglob, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
  | instr_st hgi hsp hweq hguardDef haddr =>
    rename_i r gi sp t w a v
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have hst1 : th1.status = .running :=
      (execG_status_eq (fun _ _ he => by rw [hgi] at he; exact exec_st_status_eq he) hge).trans hstat
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_gInstrGuard hr gi
    have hbeq : b = gi.guard.all (·.holds th.regs) := guard_bool_eq_of_readsVal hrg hb
    set sw0 : SymGlobalWrite := ⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩
    rcases execG_next_full hge with ⟨hgt, th'', he, hregs⟩ | ⟨hgf, hregs, rfl⟩
    · rw [hgi] at he
      obtain ⟨hregs'', _, p, x, ha, hmod, _, hglob, _, hvalEq⟩ := exec_st_global_val hsp hr hbase he
      have hb1 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hgt] at hb; exact hb
      have hrun0 : sw0.RunsAt envV M₀ p := ⟨hb1, haddr th p hr hbase ha, hmod⟩
      have hmatch0 : WriteMatches envV M₀ sw0 p t.width x :=
        ⟨rfl, hrun0, fun u hu => (hvalEq hweq u hu).1⟩
      refine ⟨r₁', ws_k, [(sw0, p, t.width, x)],
        hpost th1.regs ((hregs.trans hregs'') ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, hglob, ?_, ?_, ?_⟩
      · intro op hop; simp only [List.mem_singleton] at hop; subst hop
        exact ⟨List.mem_cons_self, hmatch0⟩
      · intro sw hsw; exact List.mem_cons_of_mem _ hsw
      · intro sw hsw a' _
        rcases List.mem_cons.mp hsw with rfl | hmem
        · exact Or.inl ⟨p, t.width, x, List.mem_cons_self⟩
        · exact Or.inr hmem
    · have hb0 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hgf] at hb; exact hb
      refine ⟨r₁', ws_k, [],
        hpost th1.regs (hregs ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, rfl, by simp, fun sw hsw => List.mem_cons_of_mem _ hsw, ?_⟩
      intro sw hsw a' hrun'
      rcases List.mem_cons.mp hsw with rfl | hmem
      · exfalso
        have h1 := hrun'.1
        rw [hb0, Option.some.injEq, Val.int.injEq] at h1
        omega
      · exact Or.inr hmem
  | instr_st8 hgi hsp ht hguardDef haddr =>
    rename_i r gi sp t a v
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have hst1 : th1.status = .running :=
      (execG_status_eq (fun _ _ he => by rw [hgi] at he; exact exec_st_status_eq he) hge).trans hstat
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_gInstrGuard hr gi
    have hbeq : b = gi.guard.all (·.holds th.regs) := guard_bool_eq_of_readsVal hrg hb
    set sw0 : SymGlobalWrite := ⟨gInstrGuardTerm r gi, r.addr a, .w8, .app1 trunc8Fn (r.opnd v)⟩
    rcases execG_next_full hge with ⟨hgt, th'', he, hregs⟩ | ⟨hgf, hregs, rfl⟩
    · rw [hgi] at he
      obtain ⟨hregs'', _, p, x, ha, hmod, hchopx, hglob, _, _⟩ := exec_st_global_val hsp hr hbase he
      rw [ht] at hmod hchopx hglob
      have hb1 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hgt] at hb; exact hb
      have hrun0 : sw0.RunsAt envV M₀ p := ⟨hb1, haddr th p hr hbase ha, hmod⟩
      have hmatch0 : WriteMatches envV M₀ sw0 p .w8 x := by
        refine ⟨rfl, hrun0, fun u' hu' => ?_⟩
        change (SymTerm.app1 trunc8Fn (r.opnd v)).evalVal envV M₀ = some u' at hu'
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu'
        obtain ⟨u, hu, hf⟩ := hu'
        obtain ⟨hag, hfit⟩ := (hr.opnd hbase v).direct u hu
        exact (fn1_evalVal_trunc8 M₀ u hfit hag hchopx hf).1
      refine ⟨r₁', ws_k, [(sw0, p, .w8, x)],
        hpost th1.regs ((hregs.trans hregs'') ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, hglob, ?_, ?_, ?_⟩
      · intro op hop; simp only [List.mem_singleton] at hop; subst hop
        exact ⟨List.mem_cons_self, hmatch0⟩
      · intro sw hsw; exact List.mem_cons_of_mem _ hsw
      · intro sw hsw a' _
        rcases List.mem_cons.mp hsw with rfl | hmem
        · exact Or.inl ⟨p, .w8, x, List.mem_cons_self⟩
        · exact Or.inr hmem
    · have hb0 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hgf] at hb; exact hb
      refine ⟨r₁', ws_k, [],
        hpost th1.regs (hregs ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, rfl, by simp, fun sw hsw => List.mem_cons_of_mem _ hsw, ?_⟩
      intro sw hsw a' hrun'
      rcases List.mem_cons.mp hsw with rfl | hmem
      · exfalso
        have h1 := hrun'.1
        rw [hb0, Option.some.injEq, Val.int.injEq] at h1
        omega
      · exact Or.inr hmem
  | instr_stv hgi hsp hweq hguardDef haddr =>
    rename_i r gi sp t w a vs
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have hst1 : th1.status = .running :=
      (execG_status_eq (fun _ _ he => by rw [hgi] at he; exact exec_stv_status_eq he) hge).trans hstat
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_gInstrGuard hr gi
    have hbeq : b = gi.guard.all (·.holds th.regs) := guard_bool_eq_of_readsVal hrg hb
    set ws_vec : List SymGlobalWrite :=
      vs.zipIdx.map fun (v, j) => ⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩
    rcases execG_next_full hge with ⟨hgt, th'', he, hregs⟩ | ⟨hgf, hregs, rfl⟩
    · rw [hgi] at he
      obtain ⟨hregs'', _, p, xs, hlen, ha, hmod, hxs, hglob⟩ := exec_stv_global_val hsp hr hbase he
      have hb1 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hgt] at hb; exact hb
      let ops : List (SymGlobalWrite × Nat × Width × Val 𝕜) :=
        (vs.zipIdx.zip xs).map fun ((v, j), x) =>
          (⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩,
            p + j * t.width.bytes, t.width, x)
      have hglob_ops : sh'.global = ops.foldl (fun g (_, a', tw, x) => g.store a' tw x) sh.global := by
        rw [hglob, foldl_stv_ops_eq vs xs hlen sh.global]
      refine ⟨r₁', ws_k, ops,
        hpost th1.regs ((hregs.trans hregs'') ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, hglob_ops, ?_, fun sw hsw => List.mem_append_right _ hsw, ?_⟩
      · intro op hop
        simp only [ops, List.mem_map] at hop
        obtain ⟨⟨⟨vj, j⟩, xj⟩, hmem_zip, rfl⟩ := hop
        have hidx_len : (vs.zipIdx.zip xs).length = vs.length := by simp [hlen]
        obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_zip
        have hk_v : k_idx < vs.length := by simpa [hidx_len] using hk_lt
        simp only [List.getElem_zip, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hk_eq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk_eq
        obtain ⟨hchop_k, hal_k, hval_k⟩ := hxs k_idx hk_v
        refine ⟨?_, rfl, ⟨hb1, haddr th p hr hbase ha k_idx hk_v, hal_k⟩, fun u hu => ?_⟩
        · simp only [ws_vec, List.mem_map]
          exact ⟨(vs[k_idx], k_idx), by
            rw [List.mem_iff_getElem]
            exact ⟨k_idx, by simp [hk_v], by simp⟩, rfl⟩
        · have hle : t.width.bits ≤ w.bits := by rw [hweq]
          have hself : Val.chop w t.width u = some u := by subst hweq; exact Val.chop_self t.width u
          exact hval_k hle u u hu hself
      · intro sw hsw a' _
        rcases List.mem_append.mp hsw with hmem_v | hmem_k
        · left
          simp only [ws_vec, List.mem_map] at hmem_v
          obtain ⟨⟨vj, j⟩, hmem_zi, rfl⟩ := hmem_v
          obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_zi
          have hk_v : k_idx < vs.length := by simpa using hk_lt
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hk_eq
          obtain ⟨rfl, rfl⟩ := hk_eq
          refine ⟨p + k_idx * t.width.bytes, t.width, xs[k_idx]'(hlen.symm ▸ hk_v), ?_⟩
          simp only [ops, List.mem_map]
          refine ⟨((vs[k_idx], k_idx), xs[k_idx]'(hlen.symm ▸ hk_v)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨k_idx, by simp [hlen, hk_v], by simp⟩
        · exact Or.inr hmem_k
    · have hb0 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hgf] at hb; exact hb
      refine ⟨r₁', ws_k, [],
        hpost th1.regs (hregs ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, rfl, by simp, fun sw hsw => List.mem_append_right _ hsw, ?_⟩
      intro sw hsw a' hrun'
      rcases List.mem_append.mp hsw with hmem_v | hmem_k
      · exfalso
        simp only [ws_vec, List.mem_map] at hmem_v
        obtain ⟨⟨_, _⟩, _, rfl⟩ := hmem_v
        have h1 := hrun'.1
        rw [hb0, Option.some.injEq, Val.int.injEq] at h1
        omega
      · exact Or.inr hmem_k
  | @seq r₀ r₁ r₂ s₁ s₂ ws₁ ws₂ e₁ e₂ hexit₁ hs₁ hs₂ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit_all hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hexit₂ : e₂ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
      fun h2 => hexit_all (by simp [h2])
    have hexit₁' : e₁ = true → ∀ sw ∈ ws₂ ++ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a := by
      intro h1 sw hsw a
      rcases List.mem_append.mp hsw with h | h
      · exact hexit₁ h1 sw h a
      · exact hexit_all (by simp [h1]) sw h a
    have hk2 : SymContT L tid envV M₀ R_env K r₁ (s₂ :: k) r_end (ws₂ ++ ws_k) :=
      SymContT.weakenHead hbase_eq hpost hexit₂ hs₂ hk
    have hk1 : SymContT L tid envV M₀ R_env K r₀ (s₁ :: s₂ :: k) r_end (ws₁ ++ (ws₂ ++ ws_k)) :=
      SymContT.cons hexit₁' hs₁ hk2
    refine ⟨r₀, ws₁ ++ (ws₂ ++ ws_k), [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      hk1, rfl, by simp, ?_, ?_⟩
    · intro sw hsw; simpa [List.append_assoc] using hsw
    · intro sw hsw _ _; exact Or.inr (by simpa [List.append_assoc] using hsw)
  | @ite_true r₀ r₁ c s₁ s₂ ws e htrue hs₁ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hc : c.holds th.regs = true := (guard_bool_eq_of_readsVal (b := true) (readsVal_guard hr c) htrue).symm
    simp only [hc, ↓reduceIte]
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      SymContT.weakenHead hbase_eq hpost hexit hs₁ hk, rfl, by simp,
      fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @ite_false r₀ r₁ c s₁ s₂ ws e hfalse hs₂ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hc : c.holds th.regs = false := (guard_bool_eq_of_readsVal (b := false) (readsVal_guard hr c) hfalse).symm
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      SymContT.weakenHead hbase_eq hpost hexit hs₂ hk, rfl, by simp,
      fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @ite_merge r₀ r₁ r₂ c s₁ s₂ ws₁ ws₂ e₁ e₂ hbase₁ hbase₂ hguardDef hdis₁ hdis₂ hfast hs₁ hs₂ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_guard hr c
    have hbeq : b = c.holds th.regs := guard_bool_eq_of_readsVal hrg hb
    cases hch : c.holds th.regs with
    | true =>
      have hb1 : (r₀.guard c).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hch] at hb; exact hb
      have hpost₁ : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf :=
        fun rf hrf => hpost rf (SymRegs.DescribesVal.merge (p := true) (by simpa [hch] using hrg)
          (fun _ => hrf) (fun h => by cases h) (fun τ k d hd => hfast rf τ k d (Or.inl ⟨hb1, hrf⟩) hd))
      have hbase₁' : r₁'.base = r₁.base := by
        rw [hbase_eq, SymRegs.base_merge]
      have hexit₁ : e₁ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
        fun h1 => hexit (by simp [h1])
      simp only [↓reduceIte]
      refine ⟨r₀, ws₁ ++ ws_k, [], hr, hbase,
        (fun hex => by simp [hstat] at hex),
        SymContT.weakenHead hbase₁' hpost₁ hexit₁ hs₁ hk, rfl, by simp, ?_, ?_⟩
      · intro sw hsw
        rcases List.mem_append.mp hsw with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      · intro sw hsw a hrun
        rcases List.mem_append.mp hsw with h12 | hk_m
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact Or.inr (List.mem_append_left _ h1)
          · exact False.elim (hdis₂ hb1 sw h2 a hrun)
        · exact Or.inr (List.mem_append_right _ hk_m)
    | false =>
      have hb0 : (r₀.guard c).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hch] at hb; exact hb
      have hpost₂ : ∀ rf : RegFile 𝕜, r₂.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf :=
        fun rf hrf => hpost rf (SymRegs.DescribesVal.merge (p := false) (by simpa [hch] using hrg)
          (fun h => by cases h) (fun _ => hrf) (fun τ k d hd => hfast rf τ k d (Or.inr ⟨hb0, hrf⟩) hd))
      have hbase₂' : r₁'.base = r₂.base := by
        rw [hbase_eq, SymRegs.base_merge, hbase₁, hbase₂]
      have hexit₂ : e₂ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
        fun h2 => hexit (by simp [h2])
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨r₀, ws₂ ++ ws_k, [], hr, hbase,
        (fun hex => by simp [hstat] at hex),
        SymContT.weakenHead hbase₂' hpost₂ hexit₂ hs₂ hk, rfl, by simp, ?_, ?_⟩
      · intro sw hsw
        rcases List.mem_append.mp hsw with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      · intro sw hsw a hrun
        rcases List.mem_append.mp hsw with h12 | hk_m
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact False.elim (hdis₁ hb0 sw h1 a hrun)
          · exact Or.inr (List.mem_append_left _ h2)
        · exact Or.inr (List.mem_append_right _ hk_m)
  | @doWhile_base r₀ r₁ b c ws hfalse hbody _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hite : SymStmtT L tid envV M₀ R_env K r₁ (.ite c (.doWhile b c) .skip) r₁' [] false :=
      SymStmtT.weaken hbase_eq hpost (SymStmtT.ite_false hfalse (SymStmtT.skip r₁))
    have hk_next : SymContT L tid envV M₀ R_env K r₀ (b :: .ite c (.doWhile b c) .skip :: k) r_end (ws ++ ([] ++ ws_k)) :=
      SymContT.cons (fun h => by cases h) hbody (SymContT.cons (fun h => by cases h) hite hk)
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      (by simpa using hk_next), rfl, by simp, fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @doWhile_step r₀ r₁ r₂ b c ws₁ ws₂ e htrue hbody hrest _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ _hsh hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hite : SymStmtT L tid envV M₀ R_env K r₁ (.ite c (.doWhile b c) .skip) r₁' ws₂ e :=
      SymStmtT.weaken hbase_eq hpost (SymStmtT.ite_true htrue hrest)
    have hk_next : SymContT L tid envV M₀ R_env K r₀ (b :: .ite c (.doWhile b c) .skip :: k) r_end (ws₁ ++ (ws₂ ++ ws_k)) :=
      SymContT.cons (fun h => by cases h) hbody (SymContT.cons hexit hite hk)
    refine ⟨r₀, ws₁ ++ (ws₂ ++ ws_k), [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      hk_next, rfl, by simp,
      (fun sw hsw => by simpa [List.append_assoc] using hsw),
      (fun sw hsw _ _ => Or.inr (by simpa [List.append_assoc] using hsw))⟩
  | weaken hbase_w hpost_w hs_inner ih =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat hreads _hsh hstep
    exact ih (hbase_eq.trans hbase_w) (fun rf hrf => hpost rf (hpost_w rf hrf)) hk hexit hr hbase hstat hreads _hsh hstep

/-- An instruction whose derivation does not exit leaves the thread not exited. -/
theorem instr_status_ne_exited {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r r' : SymRegs} {gi : GInstr}
    {ws : List SymGlobalWrite}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr gi) r' ws false)
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th) (hstat : th.status = .running)
    (hreads : ∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r)
    (hge : execG L tid gi th sh = .next th' sh') : th'.status ≠ .exited := by
  generalize hS : Stmt.instr gi = S at hs
  generalize he : false = e at hs
  induction hs generalizing th with
  | instr_pure _ _ _ _ _ _ _ _ hstep_i =>
    cases hS; exact (hstep_i th th' sh sh' hr hbase hstat hreads hge).2
  | weaken hb hp _ ih => exact ih hr hbase hstat hge hS he
  | instr_ret => cases hS; cases he
  | instr_shfl hgi hguard =>
    cases hS
    rcases execG_next_full hge with ⟨_, th'', h2, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at h2; exact (exec_shfl_ne_next h2).elim
    · rw [hguard] at hgf; cases hgf
  | instr_bar hgi hguard =>
    cases hS
    rcases execG_next_full hge with ⟨_, th'', h2, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at h2; exact (exec_bar_ne_next h2).elim
    · rw [hguard] at hgf; cases hgf
  | instr_ldm hgi hguard =>
    cases hS
    rcases execG_next_full hge with ⟨_, th'', h2, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at h2; exact (exec_ldm_ne_next h2).elim
    · rw [hguard] at hgf; cases hgf
  | instr_mma hgi hguard =>
    cases hS
    rcases execG_next_full hge with ⟨_, th'', h2, _⟩ | ⟨hgf, _, _⟩
    · rw [hgi] at h2; exact (exec_mma_ne_next h2).elim
    · rw [hguard] at hgf; cases hgf
  | instr_ldsh hgi =>
    cases hS
    have := execG_status_eq (fun th2 sh2 he2 => by
      rw [hgi] at he2; obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := exec_ldsh_next he2; rfl) hge
    rw [this, hstat]; simp
  | instr_ldvsh hgi =>
    cases hS
    have := execG_status_eq (fun th2 sh2 he2 => by
      rw [hgi] at he2
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := exec_ldvsh_next he2
      rw [thread_fold_regs]; rfl) hge
    rw [this, hstat]; simp
  | instr_stsh hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge), hstat]; simp
  | instr_stshw hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge), hstat]; simp
  | instr_st hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge), hstat]; simp
  | instr_st8 hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_st_status_eq he2) hge), hstat]; simp
  | instr_stv hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact exec_stv_status_eq he2) hge), hstat]; simp
  | instr_cpa hgi =>
    cases hS
    rw [(execG_status_eq (fun _ _ he2 => by rw [hgi] at he2; exact (exec_cpa_next he2).2.1) hge), hstat]; simp
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

/-- Compile any compositional `SymStmtT` derivation for `body : Stmt` directly into a small-step
`ThreadSim` ready for CTA & Grid interleaving composition (`sgrid_finished_finalMem_sound`)! -/
def SymStmtT.toThreadSim {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r_init r_final : SymRegs} {body : Stmt}
    {W_all : List SymGlobalWrite} {e : Bool}
    (hinit : ∀ rf : RegFile 𝕜,
      r_init.DescribesVal envV M₀ rf ∧
      r_init.BaseReadsVal envV M₀ { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid })
    (hbody : SymStmtT L tid envV M₀ R_env K r_init body r_final W_all e) :
    ThreadSim L tid envV M₀ R_env W_all body where
  State := SymRegs × (SymGlobalWrite → Prop)
  init _ := (r_init, fun _ => False)
  inv σ st :=
    ∃ ws_rem : List SymGlobalWrite,
      σ.1.DescribesVal envV M₀ st.th.regs ∧
      σ.1.BaseReadsVal envV M₀ st.th ∧
      (st.th.status = .exited → ∀ sw ∈ ws_rem, ∀ a, ¬ sw.RunsAt envV M₀ a) ∧
      SymContT L tid envV M₀ R_env K σ.1 st.cont r_final ws_rem ∧
      (∀ sw ∈ ws_rem, sw ∈ W_all) ∧
      (∀ sw ∈ W_all, ∀ a, sw.RunsAt envV M₀ a → σ.2 sw ∨ sw ∈ ws_rem)
  execd σ sw := σ.2 sw
  init_inv rf := by
    refine ⟨W_all, (hinit rf).1, (hinit rf).2, (fun h => by cases h), ?_, fun _ h => h, fun _ h _ _ => Or.inr h⟩
    have hc : SymContT L tid envV M₀ R_env K r_init [body] r_final (W_all ++ []) :=
      SymContT.cons (fun _ sw h => by cases h) hbody (SymContT.nil r_final)
    simpa using hc
  init_execd _ _ h := h
  step_sound := fun ⟨r_cur, execd_cur⟩ ⟨th, cont⟩ st' sh sh' hinv hstat hreads hshl hstep => by
    obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
    cases hcont with
    | nil =>
      simp [sexec] at hstep
    | @cons _ r₁ _ s k ws₁ ws_k e_s hexit hs hk =>
      obtain ⟨r', ws_rem', ops, hr', hbase', hexit', hcont', hglob', hops_in, hrem_sub, hrem_cov⟩ :=
        sexec_step_symStmtT hs rfl (fun _ h => h) hk hexit hr hbase hstat hreads
          (fun gi hgi => hshl gi k (by subst hgi; rfl)) hstep
      let execd' : SymGlobalWrite → Prop := fun sw => execd_cur sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops
      refine ⟨(r', execd'), ops, ⟨ws_rem', hr', hbase', hexit', hcont', ?_, ?_⟩, hglob', ?_, fun _ => Iff.rfl⟩
      · intro sw hsw; exact hsub sw (hrem_sub sw hsw)
      · intro sw hsw a hrun
        rcases hcov sw hsw a hrun with hex_old | hrem_old
        · exact Or.inl (Or.inl hex_old)
        · rcases hrem_cov sw hrem_old a hrun with hex_new | hrem_new
          · exact Or.inl (Or.inr hex_new)
          · exact Or.inr hrem_new
      · intro op hop
        obtain ⟨hmem1, hmatch⟩ := hops_in op hop
        exact ⟨hsub op.1 (List.mem_append_left _ hmem1), hmatch⟩
  bar_resume := fun σ st b hinv _ => by
    obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
    exact ⟨ws_rem, hr, hbase, fun h => by simp [SCTAConfig.setStatus] at h, hcont, hsub, hcov⟩
  done_complete := fun σ st hinv hdone sw hmem a hrun => by
    obtain ⟨ws_rem, _, _, hexit, hcont, _, hcov⟩ := hinv
    rcases hcov sw hmem a hrun with hex | hrem
    · exact hex
    · rcases hdone with hstat_ex | hnil
      · exact False.elim (hexit hstat_ex sw hrem a hrun)
      · rw [hnil] at hcont
        cases hcont
        cases hrem

/-! ## From the fork's derivations -/

/-- No instruction with a tensor-core rule of its own. -/
def tcFreeS : Stmt → Bool
  | .instr g => !isTcI g.instr
  | .seq a b => tcFreeS a && tcFreeS b
  | .ite _ a b => tcFreeS a && tcFreeS b
  | .doWhile b _ => tcFreeS b
  | .skip => true

/-- A derivation of the fork's judgment for a statement with no tensor-core instruction is one of
this judgment, for any key `K`: the certifier's output for such stretches of a kernel is reused. -/
theorem ofSymStmt {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} (K : Nat → Option Nat) {r r' : SymRegs} {s : Stmt}
    {ws : List SymGlobalWrite} {e : Bool}
    (h : SymStmt L tid envV M₀ R_env r s r' ws e) :
    tcFreeS s = true → SymStmtT L tid envV M₀ R_env K r s r' ws e := by
  induction h with
  | skip r => intro _; exact .skip r
  | instr_pure hnbra hnshfl hnbar hnstsh hnldsh hng hbase hstep =>
    intro hf; exact .instr_pure hnbra hnshfl hnbar hnstsh hnldsh (by simpa [tcFreeS] using hf) hng hbase hstep
  | seq hexit _ _ ih1 ih2 =>
    intro hf; simp only [tcFreeS, Bool.and_eq_true] at hf; exact .seq hexit (ih1 hf.1) (ih2 hf.2)
  | ite_true htrue _ ih =>
    intro hf; simp only [tcFreeS, Bool.and_eq_true] at hf; exact .ite_true htrue (ih hf.1)
  | ite_false hfalse _ ih =>
    intro hf; simp only [tcFreeS, Bool.and_eq_true] at hf; exact .ite_false hfalse (ih hf.2)
  | ite_merge hb1 hb2 hgd hd1 hd2 hfast _ _ ih1 ih2 =>
    intro hf; simp only [tcFreeS, Bool.and_eq_true] at hf
    exact .ite_merge hb1 hb2 hgd hd1 hd2 hfast (ih1 hf.1) (ih2 hf.2)
  | doWhile_base hfalse _ ih => intro hf; exact .doWhile_base hfalse (ih hf)
  | doWhile_step htrue _ _ ih1 ih2 => intro hf; exact .doWhile_step htrue (ih1 hf) (ih2 hf)
  | weaken hb hp _ ih => intro hf; exact .weaken hb hp (ih hf)
  | instr_shfl hgi hguard hsrc => intro _; exact .instr_shfl hgi hguard hsrc
  | instr_ldsh hgi hguard haddr => intro _; exact .instr_ldsh hgi hguard haddr
  | instr_stsh hgi hguard haddr hval => intro _; exact .instr_stsh hgi hguard haddr hval
  | instr_bar hgi hguard => intro _; exact .instr_bar hgi hguard
  | instr_ret hret => intro _; exact .instr_ret hret
  | instr_st => intro _; apply SymStmtT.instr_st <;> assumption
  | instr_st8 => intro _; apply SymStmtT.instr_st8 <;> assumption
  | instr_stv => intro _; apply SymStmtT.instr_stv <;> assumption

end Sol.Tc.SymTc
