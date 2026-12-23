import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 comparison kernel's symbolic run with both inputs strided (vector width 4, bool
output). Generated from the executor's output on the eq kernel by `CmpSSSymX.lean`, with each stored
value written through the comparison `c` (`fsetp` of the two input elements): in the vector path the
four 0-or-1 results are packed into one 32-bit word by three byte permutes (`prmt`) and stored at the
window's output word; in the tail path each result is stored as one byte. `CmpSSPaths.lean` checks the
records against the executor in the Lean kernel. -/

namespace Sol.CmpSS.N
def n0 : SymTerm := .var (Var.sreg (SReg.ctaidX))
def n1 : SymTerm := .const (8)
def n2 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n0 n1
def n3 : SymTerm := .var (Var.tid)
def n4 : SymTerm := .app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) n2 n3
def n5 : SymTerm := .var (Var.param 32 (Width.w32))
def n6 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) n4 n5
def n7 : SymTerm := .var (Var.param 28 (Width.w32))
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
def n18 : SymTerm := .var (Var.param 16 (Width.w64))
def n19 : SymTerm := .app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) n11 n4
def n20 : SymTerm := .const (0)
def n21 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n19 n20
def n22 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) n4 n13
def n23 : SymTerm := .app2 (Fn2.pbin (PBin.and)) n21 n22
def n24 : SymTerm := .const (4294967295)
def n25 : SymTerm := .app3 (Fn3.selp) n23 n24 n20
def n26 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) n12 n25
def n27 : SymTerm := .var (Var.param 48 (Width.w32))
def n28 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n26 n27
def n29 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n18 n28
def n30 : SymTerm := .const (63)
def n31 : SymTerm := .app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) n29 n30
def n32 : SymTerm := .const (62)
def n33 : SymTerm := .app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) n31 n32
def n34 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n33
def n35 : SymTerm := .const (18446744073709551612)
def n36 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n34 n35
def n37 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) n36 n29
def n38 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n17 n37
def n39 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n20
def n40 : SymTerm := .const (4)
def n41 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n40
def n42 : SymTerm := .var (Var.param 24 (Width.w32))
def n43 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n42
def n44 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n41 n43
def n45 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n44
def n46 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n38
def n47 : SymTerm := .const (3)
def n48 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n47
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n48 n35
def n50 : SymTerm := .var (Var.param 0 (Width.w64))
def n51 : SymTerm := .var (Var.param 40 (Width.w32))
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n51
def n53 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n52 n40
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n53
def n55 : SymTerm := .var (Var.param 52 (Width.w32))
def n56 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n55
def n57 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n38 n56
def n58 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n57 n15
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n58
def n60 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n55 n40
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n60
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n61 n60
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n62 n60
def n64 : SymTerm := .var (Var.param 8 (Width.w64))
def n65 : SymTerm := .var (Var.param 44 (Width.w32))
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n65
def n67 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n66 n40
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n67
def n69 : SymTerm := .var (Var.param 56 (Width.w32))
def n70 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n69
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n38 n70
def n72 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n71 n15
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n72
def n74 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n69 n40
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n74
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n75 n74
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n76 n74
def n78 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n38 n43
def n79 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n78
def n80 : SymTerm := .const (18446744073709551615)
def n81 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n80
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n10
def n83 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n82 n43
def n84 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n81 n83
def n85 : SymTerm := .const (18446744073709551614)
def n86 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n85
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n15
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n87 n43
def n89 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n86 n88
def n90 : SymTerm := .const (18446744073709551613)
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n90
def n92 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n47
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n92 n43
def n94 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n91 n93
def n95 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n46 n10
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n82 n56
def n97 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n96 n15
def n98 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n97
def n99 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n82 n70
def n100 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n99 n15
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n100
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n46 n15
def n103 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n87 n56
def n104 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n103 n15
def n105 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n104
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n87 n70
def n107 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n106 n15
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n107
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n46 n47
def n110 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n92 n56
def n111 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n110 n15
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n111
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n92 n70
def n114 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n113 n15
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n114
def n116 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n59
def n117 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n73
def n120 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n61
def n121 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n75
def n124 : SymTerm := .const (13120)
def n126 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n62
def n127 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n76
def n130 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n63
def n131 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n77
def n135 : SymTerm := .const (21520)
def n138 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n98
def n139 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n101
def n143 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n105
def n144 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n108
def n148 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n112
def n149 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n115

/-- The comparison `c` of `x` and `y` as 0 or 1 (`selp`). -/
def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) n10 n20
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 n124) (.app3 .prmt s2 s3 n124) n135
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

def vecW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n49, Width.w32, pack4 (selC c n116 n117) (selC c n120 n121) (selC c n126 n127) (selC c n130 n131)⟩]
def vecR : List SymGlobalRead := [⟨n10, n59, Width.w32⟩, ⟨n10, n61, Width.w32⟩, ⟨n10, n62, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n73, Width.w32⟩, ⟨n10, n75, Width.w32⟩, ⟨n10, n76, Width.w32⟩, ⟨n10, n77, Width.w32⟩]
def vecB : List SymStvBase := []
def vecG : List SymTerm := []
def tailW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n46, Width.w8, byteOf (selC c n116 n117)⟩, ⟨n10, n95, Width.w8, byteOf (selC c n138 n139)⟩,
   ⟨n10, n102, Width.w8, byteOf (selC c n143 n144)⟩, ⟨n10, n109, Width.w8, byteOf (selC c n148 n149)⟩]
def tailR : List SymGlobalRead := [⟨n10, n59, Width.w32⟩, ⟨n10, n73, Width.w32⟩, ⟨n10, n98, Width.w32⟩, ⟨n10, n101, Width.w32⟩, ⟨n10, n105, Width.w32⟩, ⟨n10, n108, Width.w32⟩, ⟨n10, n112, Width.w32⟩, ⟨n10, n115, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.CmpSS.N
