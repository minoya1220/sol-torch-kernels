import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the one-input elementwise kernel's symbolic run (bf16, vector
width 8). Generated from the executor's output on the neg kernel by `UnSymX.lean`, with each stored
value written as the op's term function of the input cell: `ut` on a 16-bit element, `vt` on a
32-bit pair. -/

namespace Sol.UnSym.N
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
def n15 : SymTerm := .const (3)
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
def n29 : SymTerm := .const (2)
def n30 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n28 n29
def n31 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n18 n30
def n32 : SymTerm := .app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) n31 n10
def n33 : SymTerm := .const (63)
def n34 : SymTerm := .app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) n31 n33
def n35 : SymTerm := .const (61)
def n36 : SymTerm := .app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) n34 n35
def n37 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n32 n36
def n38 : SymTerm := .const (18446744073709551608)
def n39 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n37 n38
def n40 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) n39 n32
def n41 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n17 n40
def n42 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n20
def n43 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n1
def n44 : SymTerm := .var (Var.param 16 (Width.w32))
def n45 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n44
def n46 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n43 n45
def n47 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n46
def n48 : SymTerm := .var (Var.param 0 (Width.w64))
def n49 : SymTerm := .var (Var.param 32 (Width.w32))
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n49
def n51 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n50 n29
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n48 n51
def n53 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n41 n10
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n52 n53
def n55 : SymTerm := .const (14)
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n54 n55
def n57 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n56 n20
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n53
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n58 n55
def n60 : SymTerm := .const (18446744073709551600)
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n59 n60
def n62 : SymTerm := .const (4)
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n62
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n1
def n65 : SymTerm := .const (12)
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n65
def n67 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n62
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n1
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n65
def n70 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n71 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n70
def n72 : SymTerm := .const (18446744073709551615)
def n73 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n72
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n75 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n74 n45
def n76 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n73 n75
def n77 : SymTerm := .const (18446744073709551614)
def n78 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n77
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n80 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n79 n45
def n81 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n78 n80
def n82 : SymTerm := .const (18446744073709551613)
def n83 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n82
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n85 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n84 n45
def n86 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n83 n85
def n87 : SymTerm := .const (18446744073709551612)
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n87
def n89 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n62
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n89 n45
def n91 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n88 n90
def n92 : SymTerm := .const (18446744073709551611)
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n92
def n94 : SymTerm := .const (5)
def n95 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n94
def n96 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n95 n45
def n97 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n93 n96
def n98 : SymTerm := .const (18446744073709551610)
def n99 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n98
def n100 : SymTerm := .const (6)
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n100
def n102 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n101 n45
def n103 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n99 n102
def n104 : SymTerm := .const (18446744073709551609)
def n105 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n104
def n106 : SymTerm := .const (7)
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n106
def n108 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n107 n45
def n109 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n105 n108
def n110 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n29
def n111 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n29
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n62
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n100
def n114 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n100
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n1
def n116 : SymTerm := .const (10)
def n117 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n116
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n116
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n65
def vecW (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n61, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n54)⟩, ⟨n10, n63, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n67)⟩, ⟨n10, n64, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n68)⟩, ⟨n10, n66, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n69)⟩]
def vecR : List SymGlobalRead := [⟨n10, n54, Width.w32⟩, ⟨n10, n67, Width.w32⟩, ⟨n10, n68, Width.w32⟩, ⟨n10, n69, Width.w32⟩]
def vecB : List SymStvBase := [⟨n61, Width.w32, 4⟩]
def vecG : List SymTerm := []
def vecX : Bool := true
def tail0W : List SymGlobalWrite := []
def tail0R : List SymGlobalRead := []
def tail0B : List SymStvBase := []
def tail0G : List SymTerm := []
def tail0X : Bool := true
def tail1W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩]
def tail1R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩]
def tail1B : List SymStvBase := []
def tail1G : List SymTerm := []
def tail1X : Bool := true
def tail2W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩]
def tail2R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩]
def tail2B : List SymStvBase := []
def tail2G : List SymTerm := []
def tail2X : Bool := true
def tail3W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩, ⟨n10, n112, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n67)⟩]
def tail3R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n67, Width.w16⟩]
def tail3B : List SymStvBase := []
def tail3G : List SymTerm := []
def tail3X : Bool := true
def tail4W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩, ⟨n10, n112, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n67)⟩, ⟨n10, n113, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n114)⟩]
def tail4R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n114, Width.w16⟩]
def tail4B : List SymStvBase := []
def tail4G : List SymTerm := []
def tail4X : Bool := true
def tail5W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩, ⟨n10, n112, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n67)⟩, ⟨n10, n113, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n114)⟩, ⟨n10, n115, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n68)⟩]
def tail5R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n114, Width.w16⟩, ⟨n10, n68, Width.w16⟩]
def tail5B : List SymStvBase := []
def tail5G : List SymTerm := []
def tail5X : Bool := true
def tail6W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩, ⟨n10, n112, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n67)⟩, ⟨n10, n113, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n114)⟩, ⟨n10, n115, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n68)⟩, ⟨n10, n117, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n118)⟩]
def tail6R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n114, Width.w16⟩, ⟨n10, n68, Width.w16⟩, ⟨n10, n118, Width.w16⟩]
def tail6B : List SymStvBase := []
def tail6G : List SymTerm := []
def tail6X : Bool := true
def tail7W (ut vt : SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n58, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54)⟩, ⟨n10, n110, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n111)⟩, ⟨n10, n112, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n67)⟩, ⟨n10, n113, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n114)⟩, ⟨n10, n115, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n68)⟩, ⟨n10, n117, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n118)⟩, ⟨n10, n119, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n69)⟩]
def tail7R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n114, Width.w16⟩, ⟨n10, n68, Width.w16⟩, ⟨n10, n118, Width.w16⟩, ⟨n10, n69, Width.w16⟩]
def tail7B : List SymStvBase := []
def tail7G : List SymTerm := []
def tail7X : Bool := true
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []
def exitX : Bool := true

end Sol.UnSym.N
