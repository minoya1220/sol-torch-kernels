import Sol.Tc.GemmBody
open PtxSem.Semantics

/-! # The mask's instructions in the parsed kernel

`Sol.TcAnyM.Mask` (`MaskK.lean`) proves facts about integer formulas read off the PTX by hand. This
file checks, against the parse (`Sol.Tc.Gemm.body`, by `rfl`), that the kernel holds those
instructions: the tile count `%r5` and the offset `%r142 = K - 64 %r5` from `%r94` (A's column
count, loaded with `%r93` from `param_0 + 8`); the chunk start `%r145 = (tid << 3) & 56` and
`%r152 = %r142 + %r145`; `%p16 = %r152 < 0`; the offset added to A's and B's first-tile pointers; the
24 zero stores to the shared stages before the first copies; and the branch on `%p16` that skips the
thread's 8 first-tile `cp.async` (its other side is empty).

It checks the instructions only, not the run: like `MaskK.lean` it is not linked to `gemm_correctT`. -/

namespace Sol.TcAnyM.MaskPin

set_option maxRecDepth 100000
open Sol.Tc.Gemm

/-- Instruction `i` of the flat parse. -/
def at_ (i : Nat) : Option Instr := ((flat body)[i]?).map (·.instr)

/-- A register's index and immediate offset in an address, if it is `[reg + off]`. -/
def adrV {t : Width} : Address (.bits t) → Option (Nat × Int)
  | .reg r o => some (r.idx, o) | .wide r o => some (r.idx, o) | _ => none

/-- `ld.param.v2` destinations. -/
def ldvV : Instr → Option (List Nat)
  | .ldv .param _ _ ds _ => some (ds.map (·.idx)) | _ => none

/-- `cvt` destination and register source. -/
def cvtV : Instr → Option (Nat × Nat)
  | .cvt _ _ _ _ _ _ d (.reg s) => some (d.idx, s.idx) | _ => none

/-- A shared `st.v4` of four zero immediates: its address. -/
def zeroV : Instr → Option (Nat × Int)
  | .stv .shared _ _ a [.imm 0, .imm 0, .imm 0, .imm 0] => adrV a | _ => none

/-- `cp.async`: destination address, source address, size, source-size register. -/
def cpV : Instr → Option ((Nat × Int) × (Nat × Int) × Nat × Nat)
  | .cpAsync d s n (some (.reg z)) => match adrV d, adrV s with
      | some a, some b => some (a, b, n, z.idx) | _, _ => none
  | _ => none

/-- Every `if c then s₁ else s₂` of a statement, with its place in the flat program. -/
def ites : Nat → Stmt → List (Nat × Guard × Stmt × Stmt) × Nat
  | n, .skip => ([], n)
  | n, .instr _ => ([], n + 1)
  | n, .seq a b => let (x, m) := ites n a; let (y, k) := ites m b; (x ++ y, k)
  | n, .ite c a b =>
      let (x, m) := ites n a; let (y, k) := ites m b; ((n, c, a, b) :: x ++ y, k)
  | n, .doWhile b _ => ites n b

/-- K: `ld.param.v2.b32 {%r93, %r94}` (PTX line 32). -/
theorem pin_k : (at_ 3).bind ldvV = some [93, 94] := by rfl

/-- The tile count (instructions 52 to 61 of the parse): `%r5 = ⌈%r94 / 64⌉`, the
formula `Mask.tilesPTX`. -/
theorem pin_tiles : ((flat body).drop 52 |>.take 10).map (·.instr) = [
    .shr ⟨.s, .w32⟩ ⟨130⟩ (.reg ⟨94⟩) (.imm 31),
    .shr ⟨.u, .w32⟩ ⟨131⟩ (.reg ⟨130⟩) (.imm 26),
    .ibin .add ⟨.s, .w32⟩ ⟨132⟩ (.reg ⟨94⟩) (.reg ⟨131⟩),
    .shr ⟨.s, .w32⟩ ⟨133⟩ (.reg ⟨132⟩) (.imm 6),
    .ibin .and ⟨.b, .w32⟩ ⟨134⟩ (.reg ⟨132⟩) (.imm (-64)),
    .setp .ne ⟨.b, .w32⟩ ⟨13⟩ (.reg ⟨94⟩) (.reg ⟨134⟩),
    .setp .gt ⟨.s, .w32⟩ ⟨14⟩ (.reg ⟨94⟩) (.imm (-1)),
    .pbin .and ⟨15⟩ (.reg ⟨14⟩) (.reg ⟨13⟩),
    .selp ⟨.b, .w32⟩ ⟨135⟩ (.imm 1) (.imm 0) (.reg ⟨15⟩),
    .ibin .add ⟨.s, .w32⟩ ⟨5⟩ (.reg ⟨133⟩) (.reg ⟨135⟩)] := by rfl

/-- The offset, `Mask.offPTX`: `%r7 = %r5 << 6`, `%r142 = %r94 - %r7`, then `%rd29` its 64-bit copy. -/
theorem pin_off : ((flat body).drop 72 |>.take 2).map (·.instr) = [
    .shl ⟨.b, .w32⟩ ⟨7⟩ (.reg ⟨5⟩) (.imm 6),
    .ibin .sub ⟨.s, .w32⟩ ⟨142⟩ (.reg ⟨94⟩) (.reg ⟨7⟩)] ∧
    (at_ 74).bind cvtV = some (29, 142) := ⟨by rfl, by rfl⟩

/-- The chunk start and the skip test, `Mask.skipPTX`: `%r145 = (%r2 << 3) & 56` (`%r2` is
`%tid.x`), `%r152 = %r142 + %r145`, `%p16 = %r152 < 0`. -/
theorem pin_skip_test :
    ((flat body).drop 78 |>.take 2).map (·.instr) = [
      .shl ⟨.b, .w32⟩ ⟨144⟩ (.reg ⟨2⟩) (.imm 3),
      .ibin .and ⟨.b, .w32⟩ ⟨145⟩ (.reg ⟨144⟩) (.imm 56)] ∧
    at_ 93 = some (.ibin .add ⟨.s, .w32⟩ ⟨152⟩ (.reg ⟨142⟩) (.reg ⟨145⟩)) ∧
    at_ 155 = some (.setp .lt ⟨.s, .w32⟩ ⟨16⟩ (.reg ⟨152⟩) (.imm 0)) := ⟨by rfl, by rfl, by rfl⟩

/-- `%rd29` goes into A's pointer (`%rd31 = %rd30 + %rd29`, …, `%rd6 = %rd26 + 2 %rd32`) and B's
(`%rd35 = %rd34 + %rd29`, …, `%rd8 = %rd27 + 2 %rd36`). -/
theorem pin_ptr :
    ((flat body).drop 83 |>.take 4).map (·.instr) = [
      .ibin .add ⟨.s, .w64⟩ ⟨31⟩ (.reg ⟨30⟩) (.reg ⟨29⟩),
      .ibin .add ⟨.s, .w64⟩ ⟨32⟩ (.reg ⟨31⟩) (.reg ⟨2⟩),
      .shl ⟨.b, .w64⟩ ⟨33⟩ (.reg ⟨32⟩) (.imm 1),
      .ibin .add ⟨.s, .w64⟩ ⟨6⟩ (.reg ⟨26⟩) (.reg ⟨33⟩)] ∧
    ((flat body).drop 98 |>.take 4).map (·.instr) = [
      .ibin .add ⟨.s, .w64⟩ ⟨35⟩ (.reg ⟨34⟩) (.reg ⟨29⟩),
      .ibin .add ⟨.s, .w64⟩ ⟨36⟩ (.reg ⟨35⟩) (.reg ⟨4⟩),
      .shl ⟨.b, .w64⟩ ⟨37⟩ (.reg ⟨36⟩) (.imm 1),
      .ibin .add ⟨.s, .w64⟩ ⟨8⟩ (.reg ⟨27⟩) (.reg ⟨37⟩)] := ⟨by rfl, by rfl⟩

/-- The zero stores before the first copies: 12 to each of A's and B's stage areas (`[%r18 + 2048 i]`,
`[%r26 + 2048 i]`, `i < 12`), all `{0, 0, 0, 0}`, then a `bar.sync` (instruction 154). -/
theorem pin_zero :
    (((flat body).take 154).filterMap fun g => zeroV g.instr) =
      (List.range 12).map (fun i => (18, (2048 * i : Int))) ++
      (List.range 12).map (fun i => (26, (2048 * i : Int))) := by rfl

/-- The branch on `%p16`: at instruction 164, `if %p16 then (nothing) else` the thread's 8
first-tile copies: 4 of A (`[%r18 + …] ← [%rd6], [%rd9], [%rd12], [%rd15]`) and 4 of B
(`[%r26 + …] ← [%rd8], [%rd10], [%rd14], [%rd16]`), each 16 bytes with the bound test's source
size. So a thread with `%r152 < 0` leaves its stage-0 chunks as the zeros stored above. -/
theorem pin_branch :
    ((ites 0 body).1.find? (·.1 = 164)).map
      (fun (_, c, a, b) => (c.pred.idx, c.neg, flat a, (flat b).filterMap fun g => cpV g.instr)) =
    some (16, false, [], [
      ((18, 0), (6, 0), 16, 160), ((19, 0), (9, 0), 16, 161),
      ((20, 0), (12, 0), 16, 162), ((21, 0), (15, 0), 16, 163),
      ((26, 0), (8, 0), 16, 164), ((27, 0), (10, 0), 16, 165),
      ((28, 0), (14, 0), 16, 166), ((29, 0), (16, 0), 16, 167)]) := by rfl

end Sol.TcAnyM.MaskPin
