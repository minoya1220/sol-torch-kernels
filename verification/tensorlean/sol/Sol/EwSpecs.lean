import Sol.EwAdd
import Sol.EwSub
import Sol.EwMul
import Sol.EwDiv
import Sol.UnSpecs

/-! # Reference computations for the two-input ops

As `UnSpecs.lean`: each `*Ref` is the PyTorch op written by hand in TensorLean's terms, separately from
what the generator reads off the kernel, and Lean checks (`rfl`) that the kernel stores exactly it.
add, sub and mul are one correctly rounded bf16 operation; div is torch's fp32 steps (widen both
inputs, `div.rn.f32`, round to nearest even bf16). For div the pair path converts both halves with one
`cvt.rn.bf16x2.f32`, not checked here. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.EwSpecs
open Sol.UnSpecs

/-- `pack(r(lo c, lo d), r(hi c, hi d))`: the computation on each pair of bf16 halves. -/
def pairRef2 (r : SymTerm → SymTerm → SymTerm) (c d : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (r (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))

def widen (x : SymTerm) : SymTerm := .app1 (.cvtData none m0 (.flt .f32) (.flt .bf16) .w32 .w16) x
def toBf16 (x : SymTerm) : SymTerm := .app1 (.cvtData none m0 (.flt .bf16) (.flt .f32) .w16 .w32) x

def addRef (x y : SymTerm) : SymTerm := .app2 (.fbin .add m0 .bf16) x y
def subRef (x y : SymTerm) : SymTerm := .app2 (.fbin .sub m0 .bf16) x y
def mulRef (x y : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .bf16) x y
def divRef (x y : SymTerm) : SymTerm := toBf16 (.app2 (.fbin .div m0 .f32) (widen x) (widen y))

theorem add_ut : Sol.EwAdd.ut = addRef := rfl
theorem add_vt : Sol.EwAdd.vt = pairRef2 addRef := rfl
theorem sub_ut : Sol.EwSub.ut = subRef := rfl
theorem sub_vt : Sol.EwSub.vt = pairRef2 subRef := rfl
theorem mul_ut : Sol.EwMul.ut = mulRef := rfl
theorem mul_vt : Sol.EwMul.vt = pairRef2 mulRef := rfl
theorem div_ut : Sol.EwDiv.ut = divRef := rfl

end Sol.EwSpecs
