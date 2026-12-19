import Sol.AddBody
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-!
# The add kernel (bf16, vec8) for one fixed launch

Launch: one CTA of 256 threads. `a`, `b`, `out` at byte addresses 4096, 8192, 12288. Two rows of
16 elements (row stride 16 elements for all three), windows of 8 elements: 2 windows per row,
4 threads with work. Parameter offsets as in the PTX (param_6, offset 36, is not read).
-/

namespace Sol.AddConc
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, false), (8, .w64, false), (16, .w64, false), (24, .w32, false), (28, .w32, false),
   (32, .w32, false), (36, .w32, false), (40, .w32, false), (44, .w32, false), (48, .w32, false)]

def aBase : Nat := 4096
def bBase : Nat := 8192
def oBase : Nat := 12288

/-- The launch's parameter values, by offset and width. -/
def pval : Nat → Width → Option ℤ
  | 0, .w64 => some 4096 | 8, .w64 => some 8192 | 16, .w64 => some 12288
  | 24, .w32 => some 16   -- row length (elements)
  | 28, .w32 => some 2    -- windows per row
  | 32, .w32 => some 4    -- threads with work
  | 36, .w32 => some 0
  | 40, .w32 => some 16 | 44, .w32 => some 16 | 48, .w32 => some 16  -- row strides
  | _, _ => none

/-- Thread `tid`'s constants (one CTA, so every CTA index is 0). -/
def ce (tid : Nat) : Var → Option ℤ
  | .tid => some tid
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 0
  | .sreg .ctaidZ => some 0
  | .param off w => pval off w
  | _ => none

def dec : SymTerm → Option Bool
  | .const 0 => some false
  | .const 1 => some true
  | _ => none

def run (t : Nat) : Option PureExecResult :=
  pathExec block ps (concTerm (ce t)) dec initPureRegs0 Sol.AddBf16.body

/-! ## Specification, written from the PyTorch definition (not from the executor)

`out[r][c] = a[r][c] + b[r][c]` in bf16 with round-to-nearest-even (PTX `add.bf16`, default
rounding). Memory holds pairs of bf16 in 32-bit little-endian cells: element `2k` is the low half
of cell `k`, element `2k+1` the high half. -/

def addBf16 (x y : SymTerm) : SymTerm :=
  .app2 (.fbin .add { rnd := none, ftz := false, sat := false, approx := false, full := false } .bf16) x y

def cell (base : Nat) (r k : Nat) : SymTerm := .app1 (.initCell .w32) (.const ((base + 32 * r + 4 * k : Nat) : ℤ))

/-- Output cell `k` (elements `2k`, `2k+1`) of row `r`. -/
def specVal (r k : Nat) : SymTerm :=
  .app2 (.pack .b32)
    (addBf16 (.app1 (.lo .b32) (cell aBase r k)) (.app1 (.lo .b32) (cell bBase r k)))
    (addBf16 (.app1 (.hi .b32) (cell aBase r k)) (.app1 (.hi .b32) (cell bBase r k)))

def outAddr (r k : Nat) : Nat := oBase + 32 * r + 4 * k

/-- The write a thread `i < 4` makes as its `j`-th store: row `i / 2`, window `i % 2`. -/
def specWrite (i j : Nat) : SymGlobalWrite :=
  { guard := .const 1, addr := .const (outAddr (i / 2) (4 * (i % 2) + j) : ℤ), width := .w32,
    val := specVal (i / 2) (4 * (i % 2) + j) }

def specWrites (i : Nat) : List SymGlobalWrite :=
  if i < 4 then (List.range 4).map (specWrite i) else []

def tup (w : SymGlobalWrite) : SymTerm × SymTerm × Width × SymTerm := (w.guard, w.addr, w.width, w.val)

/-- Reads stay at least 8 bytes below the output. -/
def readOk (r : SymGlobalRead) : Bool :=
  match r.addr with
  | .const a => decide (0 ≤ a ∧ a + r.width.bytes + 8 ≤ (oBase : ℤ))
  | _ => false

def stvOk (b : SymStvBase) : Bool :=
  match b.addr with
  | .const p => decide (0 ≤ p ∧ p + b.len * b.width.bytes < 2 ^ 64)
  | _ => false

/-- Structural equality on the term shapes the add kernel produces (anything else: `false`).
The library's `DecidableEq SymTerm` is far slower to reduce in the kernel. -/
def teq : SymTerm → SymTerm → Bool
  | .const a, .const b => decide (a = b)
  | .app1 f a, .app1 g b => decide (f = g) && teq a b
  | .app2 f a b, .app2 g c d => decide (f = g) && teq a c && teq b d
  | .var u, .var v => decide (u = v)
  | .app3 f a b c, .app3 g x y z => decide (f = g) && teq a x && teq b y && teq c z
  | _, _ => false

theorem eq_of_teq : ∀ {x y : SymTerm}, teq x y = true → x = y
  | .const a, .const b, h => by simp only [teq, decide_eq_true_eq] at h; rw [h]
  | .app1 f a, .app1 g b, h => by
    simp only [teq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eq_of_teq h.2]
  | .app2 f a b, .app2 g c d, h => by
    simp only [teq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, eq_of_teq h.1.2, eq_of_teq h.2]
  | .var u, .var v, h => by simp only [teq, decide_eq_true_eq] at h; rw [h]
  | .app3 f a b c, .app3 g x y z, h => by
    simp only [teq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, eq_of_teq h.1.1.2, eq_of_teq h.1.2, eq_of_teq h.2]
  | .const _, .var _, h | .const _, .app1 .., h | .const _, .app2 .., h | .const _, .app3 .., h
  | .const _, .unknown, h => by simp [teq] at h
  | .var _, .const _, h | .var _, .app1 .., h | .var _, .app2 .., h | .var _, .app3 .., h
  | .var _, .unknown, h | .unknown, _, h => by simp [teq] at h
  | .app3 .., .const _, h | .app3 .., .var _, h | .app3 .., .app1 .., h | .app3 .., .app2 .., h
  | .app3 .., .unknown, h => by simp [teq] at h
  | .app1 .., .const _, h | .app1 .., .var _, h | .app1 .., .app2 .., h | .app1 .., .app3 .., h
  | .app1 .., .unknown, h => by simp [teq] at h
  | .app2 .., .const _, h | .app2 .., .var _, h | .app2 .., .app1 .., h | .app2 .., .app3 .., h
  | .app2 .., .unknown, h => by simp [teq] at h

def weq (w v : SymGlobalWrite) : Bool :=
  teq w.guard v.guard && teq w.addr v.addr && decide (w.width = v.width) && teq w.val v.val

def wsEq : List SymGlobalWrite → List SymGlobalWrite → Bool
  | [], [] => true
  | w :: ws, v :: vs => weq w v && wsEq ws vs
  | _, _ => false

theorem eq_of_wsEq : ∀ {ws vs : List SymGlobalWrite}, wsEq ws vs = true → ws = vs
  | [], [], _ => rfl
  | w :: ws, v :: vs, h => by
    simp only [wsEq, weq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg, ha⟩, hw⟩, hv⟩, hr⟩ := h
    have : w = v := by
      cases w; cases v
      simp only at hg ha hw hv
      rw [eq_of_teq hg, eq_of_teq ha, hw, eq_of_teq hv]
    rw [this, eq_of_wsEq hr]
  | [], _ :: _, h | _ :: _, [], h => by simp [wsEq] at h

def check (n : Nat) : Bool :=
  match run n with
  | none => false
  | some r => wsEq r.writes (specWrites n) && r.reads.all readOk &&
      r.stvBases.all stvOk && r.iteGuards.isEmpty

end Sol.AddConc
