import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the one-input elementwise kernel's symbolic run (fp32, vector width
4). Generated from the executor's output on the fp32 neg kernel by `F32USymX.lean`, with each stored
value written as the op's term function `ut` of the input element: in the vector path the elements
are the low and high 32-bit halves of the 64-bit input loads, in the tail path they are 32-bit
loads. `F32UPaths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.F32U.N
def n0 : SymTerm := .var (Var.sreg (SReg.ctaidX))
def n1 : SymTerm := .const (8)
def n2 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n0 n1
def n3 : SymTerm := .var (Var.tid)
def n4 : SymTerm := .app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) n2 n3
def n5 : SymTerm := .var (Var.param 24 (Width.w32))
def n6 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) n4 n5
def n7 : SymTerm := .var (Var.param 20 (Width.w32))
def n8 : SymTerm := .const (2147483647)
def n9 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) n7 n8
def n10 : SymTerm := .const (1)
def n11 : SymTerm := .app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) n9 n10
def n12 : SymTerm := .app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) n4 n11
def n13 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n12 n11
def n14 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) n4 n13
def n15 : SymTerm := .const (2)
def n16 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n14 n15
def n17 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n16
def n18 : SymTerm := .var (Var.param 8 (Width.w64))
def n19 : SymTerm := .app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) n11 n4
def n20 : SymTerm := .const (0)
def n21 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n19 n20
def n22 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) n4 n13
def n23 : SymTerm := .app2 (Fn2.pbin (PBin.and)) n21 n22
def n24 : SymTerm := .const (4294967295)
def n25 : SymTerm := .app3 (Fn3.selp) n23 n24 n20
def n26 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) n12 n25
def n27 : SymTerm := .var (Var.param 36 (Width.w32))
def n28 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n27
def n29 : SymTerm := .const (4)
def n30 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n28 n29
def n31 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n18 n30
def n32 : SymTerm := .app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) n31 n15
def n33 : SymTerm := .const (62)
def n34 : SymTerm := .app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) n32 n33
def n35 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n32 n34
def n36 : SymTerm := .const (18446744073709551612)
def n37 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n35 n36
def n38 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) n37 n32
def n39 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n17 n38
def n40 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n20
def n41 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n29
def n42 : SymTerm := .var (Var.param 16 (Width.w32))
def n43 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n42
def n44 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n41 n43
def n45 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n44
def n46 : SymTerm := .var (Var.param 0 (Width.w64))
def n47 : SymTerm := .var (Var.param 32 (Width.w32))
def n48 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n47
def n49 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n48 n29
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n49
def n51 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n39 n15
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n51
def n53 : SymTerm := .const (12)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n51
def n57 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n53
def n58 : SymTerm := .const (18446744073709551600)
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n57 n58
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n29
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n1
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n53
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n64 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n39 n43
def n65 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n64
def n66 : SymTerm := .const (18446744073709551615)
def n67 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n66
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n10
def n69 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n68 n43
def n70 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n67 n69
def n71 : SymTerm := .const (18446744073709551614)
def n72 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n71
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n15
def n74 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n73 n43
def n75 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n72 n74
def n76 : SymTerm := .const (18446744073709551613)
def n77 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n76
def n78 : SymTerm := .const (3)
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n78
def n80 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n79 n43
def n81 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n77 n80
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n29
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n29
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n1
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n53
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53

def vecW (ut : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n59, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52))⟩, ⟨n10, n60, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52))⟩, ⟨n10, n61, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n63))⟩, ⟨n10, n62, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n63))⟩]
def vecR : List SymGlobalRead := [⟨n10, n52, Width.w64⟩, ⟨n10, n63, Width.w64⟩]
def vecB : List SymStvBase := [⟨n59, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW (ut : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n56, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n52)⟩, ⟨n10, n82, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n83)⟩, ⟨n10, n84, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n63)⟩, ⟨n10, n85, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n86)⟩]
def tailR : List SymGlobalRead := [⟨n10, n52, Width.w32⟩, ⟨n10, n83, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n86, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32U.N
