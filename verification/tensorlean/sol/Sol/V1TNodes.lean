import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 three-input elementwise kernel compiled with vector width 1
(the variant the builder launches when the row has one element). Generated from the executor's output
on the fp32 clamp kernel by `V1TSymX.lean`. Each thread stores one element, `u` of the three input
elements. `V1TPaths.lean` checks the records against the executor. -/

namespace Sol.V1T.N
def n0 : SymTerm := .var (Var.sreg (SReg.ctaidX))
def n1 : SymTerm := .const (8)
def n2 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n0 n1
def n3 : SymTerm := .var (Var.tid)
def n4 : SymTerm := .app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) n2 n3
def n5 : SymTerm := .var (Var.param 40 (Width.w32))
def n6 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) n4 n5
def n7 : SymTerm := .var (Var.param 36 (Width.w32))
def n8 : SymTerm := .const (2147483647)
def n9 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) n7 n8
def n10 : SymTerm := .const (1)
def n11 : SymTerm := .app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) n9 n10
def n12 : SymTerm := .app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) n4 n11
def n13 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n12 n11
def n14 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) n4 n13
def n15 : SymTerm := .const (0)
def n16 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n14 n15
def n17 : SymTerm := .var (Var.param 32 (Width.w32))
def n18 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) n14 n17
def n19 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n16 n18
def n20 : SymTerm := .var (Var.param 24 (Width.w64))
def n21 : SymTerm := .app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) n11 n4
def n22 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n21 n15
def n23 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) n4 n13
def n24 : SymTerm := .app2 (Fn2.pbin (PBin.and)) n22 n23
def n25 : SymTerm := .const (4294967295)
def n26 : SymTerm := .app3 (Fn3.selp) n24 n25 n15
def n27 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) n12 n26
def n28 : SymTerm := .var (Var.param 60 (Width.w32))
def n29 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n27 n28
def n30 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n29
def n31 : SymTerm := .app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) n14
def n32 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n30 n31
def n33 : SymTerm := .const (2)
def n34 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n32 n33
def n35 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n20 n34
def n36 : SymTerm := .var (Var.param 0 (Width.w64))
def n37 : SymTerm := .var (Var.param 48 (Width.w32))
def n38 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n27 n37
def n39 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n38
def n40 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n31
def n41 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n40 n33
def n42 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n36 n41
def n43 : SymTerm := .var (Var.param 8 (Width.w64))
def n44 : SymTerm := .var (Var.param 52 (Width.w32))
def n45 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n27 n44
def n46 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n45
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n31
def n48 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n47 n33
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n43 n48
def n50 : SymTerm := .var (Var.param 16 (Width.w64))
def n51 : SymTerm := .var (Var.param 56 (Width.w32))
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n27 n51
def n53 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n52
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n53 n31
def n55 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n54 n33
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n55

def workW (u : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n35, Width.w32, u (.app1 (Fn1.initCell Width.w32) n42) (.app1 (Fn1.initCell Width.w32) n49) (.app1 (Fn1.initCell Width.w32) n56)⟩]
def workR : List SymGlobalRead := [⟨n10, n42, Width.w32⟩, ⟨n10, n49, Width.w32⟩, ⟨n10, n56, Width.w32⟩]

end Sol.V1T.N
