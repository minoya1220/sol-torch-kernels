import Sol.Tc.GemmBody
open PtxSem.Semantics

/-! Proves nothing: prints the GEMM kernel's k-step block (instructions 479 to 582 of the parse), one
line each, for `gen/gen_tc_block.py` and `gen/gen_tc_kstep.py`. Run with `lake env lean`. -/
def opd {w : Width} : Operand (.bits w) → String
  | .reg r => s!"r{r.idx}" | .imm z => s!"#{z}" | .shared o => s!"sh{o}"
def adr {w : Width} : Address (.bits w) → String
  | .reg r o => s!"[r{r.idx}+{o}]" | .imm a => s!"[{a}]" | .wide r o => s!"[w r{r.idx}+{o}]" | .shared o => s!"[sh{o}]"
def regs (rs : List (Reg B32)) : String := String.intercalate "," (rs.map fun r => s!"r{r.idx}")
def show1 : Instr → String
  | .ibin op t d a b => s!"ibin {repr op} {repr t} r{d.idx} {opd a} {opd b}"
  | .shr t d a n => s!"shr {repr t} r{d.idx} {opd a} {opd n}"
  | .fbin op m t d a b => s!"fbin {repr op} {repr m} {repr t} r{d.idx} {opd a} {opd b}"
  | .ldmatrix tr ds a => s!"ldmatrix tr={tr} {regs ds} {adr a}"
  | .mmaSync _ _ d a b c f => s!"mma d={regs d} a={regs a} b={regs b} c={regs c} f16={f}"
  | _ => "OTHER"
#eval do
  for (g, k) in ((Sol.Tc.Gemm.flat Sol.Tc.Gemm.body).drop 479 |>.take 104).zipIdx do
    IO.println s!"{k} g={g.guard.isSome} {show1 g.instr}"
