import Sol.B16NNodes
import Sol.B16MEval

/-! # Address facts for the 16-bit two-input kernel with a strided first input and a contiguous second

This kernel is the `B16M` kernel with the two inputs' roles exchanged (`B16NNodes.lean`): the contiguous
input is read through parameters 8 and 44, the strided one through 0, 40 and 52. For a shape `s` in which
`s.a`, `s.sa` are the contiguous input's pointer and row stride (as in `B16M`), and `b`, `sb`, `ssb` the
strided input's, the thread's environment is `envIN s b sb ssb`, which puts `s.a` at offset 8 and `b` at
offset 0. Each term of this kernel evaluates under `envIN` exactly as the matching `B16M` term does under
`envIM` (definitional equality), so every `B16M` lemma carries over unchanged. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16N
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT PreW qW rFacts ptrFacts envI)
open Sol.UsB (envIS PreS Sh.AS)

/-- The kernel's integer valuation: the contiguous input at offsets 8 and 44, the strided input at 0,
40 and 52. -/
def envIN (s : Sh) (b sb ssb : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some b
  | .param 8 .w64 => some s.a
  | .param 16 .w64 => some s.o
  | .param 24 .w32 => some s.n
  | .param 28 .w32 => some s.W
  | .param 32 .w32 => some s.T
  | .param 40 .w32 => some sb
  | .param 44 .w32 => some s.sa
  | .param 48 .w32 => some s.so
  | .param 52 .w32 => some ssb
  | _ => none


theorem e6 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n6.eval (envIN s b sb ssb) = some (if s.T ≤ s.t then 1 else 0) :=
  B16M.e6 h b sb ssb

theorem e26 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n26.eval (envIN s b sb ssb) = some s.q :=
  B16M.e26 h b sb ssb

theorem e41 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n41.eval (envIN s b sb ssb) = some (8 * s.r) :=
  B16M.e41 h b sb ssb

theorem e47 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n47.eval (envIN s b sb ssb) = some (if s.n < 8 * s.r + 8 then 1 else 0) :=
  B16M.e47 h b sb ssb

theorem e57 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n57.eval (envIN s b sb ssb) = some 0 :=
  B16M.e57 h b sb ssb

theorem e54 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n54.eval (envIN s b sb ssb) = some (s.A + 16 * s.r) :=
  B16M.e54 h b sb ssb

theorem e58 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n58.eval (envIN s b sb ssb) = some (s.P + 16 * s.r) :=
  B16M.e58 h b sb ssb

theorem e61 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n61.eval (envIN s b sb ssb) = some (s.P + 16 * s.r) :=
  B16M.e61 h b sb ssb

theorem e63 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n63.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  B16M.e63 h b sb ssb

theorem e64 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n64.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  B16M.e64 h b sb ssb

theorem e66 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n66.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  B16M.e66 h b sb ssb

theorem e67 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n67.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 4) :=
  B16M.e67 h b sb ssb

theorem e68 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n68.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 8) :=
  B16M.e68 h b sb ssb

theorem e69 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n69.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 12) :=
  B16M.e69 h b sb ssb

theorem e89 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n89.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r then 1 else 0) :=
  B16M.e89 h b sb ssb

theorem e94 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n94.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 1 then 1 else 0) :=
  B16M.e94 h b sb ssb

theorem e99 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n99.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 2 then 1 else 0) :=
  B16M.e99 h b sb ssb

theorem e104 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n104.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 3 then 1 else 0) :=
  B16M.e104 h b sb ssb

theorem e109 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n109.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 4 then 1 else 0) :=
  B16M.e109 h b sb ssb

theorem e115 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n115.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 5 then 1 else 0) :=
  B16M.e115 h b sb ssb

theorem e121 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n121.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 6 then 1 else 0) :=
  B16M.e121 h b sb ssb

theorem e127 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n127.eval (envIN s b sb ssb) = some (if s.n ≤ 8 * s.r + 7 then 1 else 0) :=
  B16M.e127 h b sb ssb

theorem e128 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n128.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 2) :=
  B16M.e128 h b sb ssb

theorem e129 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n129.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 2) :=
  B16M.e129 h b sb ssb

theorem e133 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n133.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  B16M.e133 h b sb ssb

theorem e137 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n137.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 6) :=
  B16M.e137 h b sb ssb

theorem e138 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n138.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 6) :=
  B16M.e138 h b sb ssb

theorem e142 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n142.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  B16M.e142 h b sb ssb

theorem e147 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n147.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 10) :=
  B16M.e147 h b sb ssb

theorem e148 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n148.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 10) :=
  B16M.e148 h b sb ssb

theorem e152 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n152.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  B16M.e152 h b sb ssb

theorem e79 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n79.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r) * ssb)) :=
  B16M.e79 h hs

theorem e81 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n81.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  B16M.e81 h hs

theorem e82 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n82.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  B16M.e82 h hs

theorem e83 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n83.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  B16M.e83 h hs

theorem e84 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n84.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  B16M.e84 h hs

theorem e85 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n85.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  B16M.e85 h hs

theorem e86 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n86.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  B16M.e86 h hs

theorem e87 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n87.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 7) * ssb)) :=
  B16M.e87 h hs

theorem e132 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n132.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 1) * ssb)) :=
  B16M.e132 h hs

theorem e136 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n136.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 2) * ssb)) :=
  B16M.e136 h hs

theorem e141 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n141.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 3) * ssb)) :=
  B16M.e141 h hs

theorem e145 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n145.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 4) * ssb)) :=
  B16M.e145 h hs

theorem e151 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n151.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 5) * ssb)) :=
  B16M.e151 h hs

theorem e155 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n155.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 2 * ((8 * s.r + 6) * ssb)) :=
  B16M.e155 h hs


end Sol.B16N
