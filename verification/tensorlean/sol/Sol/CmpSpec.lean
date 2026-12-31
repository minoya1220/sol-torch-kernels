import Sol.WarpEnv

/-!
# What a comparison kernel stores

The terms that the twelve comparison templates (`Cmp*Theorem`) use to state the stored values, and those values as
integers: a comparison as 0 or 1 (`selC`), four of them packed into one word (`pack4`), and one as a byte (`byteOf`).
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The comparison `c` of `x` and `y` as 0 or 1 (`selp`). -/
def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) (.const 1) (.const 0)
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 (.const 13120)) (.app3 .prmt s2 s3 (.const 13120)) (.const 21520)
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

omit [IsStrictOrderedRing 𝕜] in
/-- A comparison's 0-or-1 value: 1 where `c` gives 1, 0 where it gives another value. -/
theorem selC_val {c : Fn2} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {x y : SymTerm} {u : Val 𝕜}
    (h : (SymTerm.app2 c x y).evalVal env M = some u) :
    (selC c x y).evalVal env M = some (.int (if u = .int 1 then 1 else 0)) := by
  unfold selC
  rw [show (SymTerm.app3 .selp (.app2 c x y) (.const 1) (.const 0)).evalVal env M =
      ((SymTerm.app2 c x y).evalVal env M).bind (fun d => if d = .int 1 then some (.int 1) else some (.int 0))
      from rfl, h, Option.bind_some]
  split_ifs <;> rfl

omit [IsStrictOrderedRing 𝕜] in
/-- Four 0-or-1 results packed by the kernel's two byte permutes: result `j` in byte `j`. -/
theorem pack4_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s0 s1 s2 s3 : SymTerm} {b0 b1 b2 b3 : Bool}
    (h0 : s0.evalVal env M = some (.int (if b0 then 1 else 0)))
    (h1 : s1.evalVal env M = some (.int (if b1 then 1 else 0)))
    (h2 : s2.evalVal env M = some (.int (if b2 then 1 else 0)))
    (h3 : s3.evalVal env M = some (.int (if b3 then 1 else 0))) :
    (pack4 s0 s1 s2 s3).evalVal env M = some (.int ((if b0 then 1 else 0) + 256 * (if b1 then 1 else 0) +
      65536 * (if b2 then 1 else 0) + 16777216 * (if b3 then 1 else 0))) := by
  simp only [pack4, SymTerm.evalVal, h0, h1, h2, h3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

omit [IsStrictOrderedRing 𝕜] in
/-- A 0-or-1 result as the byte the tail stores. -/
theorem byte_val {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {s : SymTerm} {b : Bool}
    (h : s.evalVal env M = some (.int (if b then 1 else 0))) :
    (byteOf s).evalVal env M = some (.int (if b then 1 else 0)) := by
  rw [show (byteOf s).evalVal env M = (s.evalVal env M).bind (fun d => Fn1.evalVal M (Fn1.cvtData none
      { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false Width.w8)
      (CTy.int false Width.w16) Width.w8 Width.w16) d) from rfl, h]
  cases b <;> rfl

end Sol

#print axioms Sol.pack4_val
#print axioms Sol.byte_val
