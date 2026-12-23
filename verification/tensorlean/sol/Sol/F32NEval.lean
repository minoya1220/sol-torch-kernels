import Sol.F32NNodes
import Sol.F32MEval

/-! # Address facts for the fp32 two-input kernel with a strided first input and a contiguous second

This kernel is the `F32M` kernel with the two inputs' roles exchanged (`F32NNodes.lean`): the contiguous
input is read through parameters 8 and 44, the strided one through 0, 40 and 52. For a shape `s` in
which `s.a`, `s.sa` are the contiguous input's pointer and row stride (as in `F32M`), and `b`, `sb`,
`ssb` the strided input's, the thread's environment is `envIN s b sb ssb`, which puts `s.a` at offset 8
and `b` at offset 0. Each term of this kernel evaluates under `envIN` exactly as the matching `F32M` term
does under `envIM` (`rfl`), so every `F32M` lemma carries over unchanged. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32N
open Sol.F32 (Sh Sh.t Sh.q Sh.r Sh.P Sh.A PreT PreW qW rFacts ptrFacts envI)
open Sol.F32S (envIS PreS Sh.AS)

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
  F32M.e6 h b sb ssb

theorem e26 {s : Sh} (h : PreT s) (b sb ssb : ℤ) : N.n26.eval (envIN s b sb ssb) = some (s.q) :=
  F32M.e26 h b sb ssb

theorem e39 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n39.eval (envIN s b sb ssb) = some (4 * s.r) :=
  F32M.e39 h b sb ssb

theorem e45 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n45.eval (envIN s b sb ssb) = some (if s.n < 4 * s.r + 4 then 1 else 0) :=
  F32M.e45 h b sb ssb

theorem e52 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n52.eval (envIN s b sb ssb) = some (s.A + 16 * s.r) :=
  F32M.e52 h b sb ssb

theorem e55 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n55.eval (envIN s b sb ssb) = some (0) :=
  F32M.e55 h b sb ssb

theorem e56 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n56.eval (envIN s b sb ssb) = some (s.P + 16 * s.r) :=
  F32M.e56 h b sb ssb

theorem e59 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n59.eval (envIN s b sb ssb) = some (s.P + 16 * s.r) :=
  F32M.e59 h b sb ssb

theorem e60 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n60.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  F32M.e60 h b sb ssb

theorem e61 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n61.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  F32M.e61 h b sb ssb

theorem e62 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n62.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  F32M.e62 h b sb ssb

theorem e63 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n63.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 8) :=
  F32M.e63 h b sb ssb

theorem e79 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n79.eval (envIN s b sb ssb) = some (if s.n ≤ 4 * s.r then 1 else 0) :=
  F32M.e79 h b sb ssb

theorem e84 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n84.eval (envIN s b sb ssb) = some (if s.n ≤ 4 * s.r + 1 then 1 else 0) :=
  F32M.e84 h b sb ssb

theorem e89 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n89.eval (envIN s b sb ssb) = some (if s.n ≤ 4 * s.r + 2 then 1 else 0) :=
  F32M.e89 h b sb ssb

theorem e95 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n95.eval (envIN s b sb ssb) = some (if s.n ≤ 4 * s.r + 3 then 1 else 0) :=
  F32M.e95 h b sb ssb

theorem e96 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n96.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 4) :=
  F32M.e96 h b sb ssb

theorem e97 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n97.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 4) :=
  F32M.e97 h b sb ssb

theorem e101 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n101.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 8) :=
  F32M.e101 h b sb ssb

theorem e105 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n105.eval (envIN s b sb ssb) = some ((s.P + 16 * s.r) + 12) :=
  F32M.e105 h b sb ssb

theorem e106 {s : Sh} (h : PreW s) (b sb ssb : ℤ) : N.n106.eval (envIN s b sb ssb) = some ((s.A + 16 * s.r) + 12) :=
  F32M.e106 h b sb ssb

theorem e73 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n73.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r) * ssb)) :=
  F32M.e73 h hs

theorem e75 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n75.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  F32M.e75 h hs

theorem e76 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n76.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  F32M.e76 h hs

theorem e77 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n77.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  F32M.e77 h hs

theorem e100 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n100.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 1) * ssb)) :=
  F32M.e100 h hs

theorem e104 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n104.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 2) * ssb)) :=
  F32M.e104 h hs

theorem e109 {s : Sh} (h : PreW s) {b sb ssb : ℤ} (hs : PreS s b sb ssb) :
    N.n109.eval (envIN s b sb ssb) = some (Sh.AS s b sb + 4 * ((4 * s.r + 3) * ssb)) :=
  F32M.e109 h hs


end Sol.F32N
