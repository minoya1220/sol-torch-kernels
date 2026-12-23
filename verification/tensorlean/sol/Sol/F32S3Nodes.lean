import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 three-input elementwise kernel whose inputs all have an
arbitrary row stride (`row_steps = (None, None, None)`), read off TensorLean's executor on the fp32
addcmul kernel by `F32S3SymX.lean`. The stored values are parameters (`tt` of the three input
elements). `F32S3Paths.lean` checks the records against the executor. -/

namespace Sol.F32S3.N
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
def n15 : SymTerm := .const (2)
def n16 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n14 n15
def n17 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n16
def n18 : SymTerm := .var (Var.param 24 (Width.w64))
def n19 : SymTerm := .app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) n11 n4
def n20 : SymTerm := .const (0)
def n21 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n19 n20
def n22 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) n4 n13
def n23 : SymTerm := .app2 (Fn2.pbin (PBin.and)) n21 n22
def n24 : SymTerm := .const (4294967295)
def n25 : SymTerm := .app3 (Fn3.selp) n23 n24 n20
def n26 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) n12 n25
def n27 : SymTerm := .var (Var.param 60 (Width.w32))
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
def n42 : SymTerm := .var (Var.param 32 (Width.w32))
def n43 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n42
def n44 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n41 n43
def n45 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n44
def n46 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n39 n15
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n46
def n48 : SymTerm := .const (12)
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n47 n48
def n50 : SymTerm := .const (18446744073709551600)
def n51 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n49 n50
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n51 n29
def n53 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n51 n1
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n51 n48
def n55 : SymTerm := .var (Var.param 0 (Width.w64))
def n56 : SymTerm := .var (Var.param 48 (Width.w32))
def n57 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n56
def n58 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n57 n29
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n55 n58
def n60 : SymTerm := .var (Var.param 64 (Width.w32))
def n61 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n60
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n39 n61
def n63 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n62 n15
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n63
def n65 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n60 n29
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n65
def n67 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n65
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n67 n65
def n69 : SymTerm := .var (Var.param 8 (Width.w64))
def n70 : SymTerm := .var (Var.param 52 (Width.w32))
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n70
def n72 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n71 n29
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n69 n72
def n74 : SymTerm := .var (Var.param 68 (Width.w32))
def n75 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n74
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n39 n75
def n77 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n76 n15
def n78 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n77
def n79 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n74 n29
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n78 n79
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n80 n79
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n79
def n83 : SymTerm := .var (Var.param 16 (Width.w64))
def n84 : SymTerm := .var (Var.param 56 (Width.w32))
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n84
def n86 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n85 n29
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n83 n86
def n88 : SymTerm := .var (Var.param 72 (Width.w32))
def n89 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n88
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n39 n89
def n91 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n90 n15
def n92 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n87 n91
def n93 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n88 n29
def n94 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n92 n93
def n95 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n94 n93
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n95 n93
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n39 n43
def n98 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n97
def n99 : SymTerm := .const (18446744073709551615)
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n99
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n10
def n102 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n101 n43
def n103 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n100 n102
def n104 : SymTerm := .const (18446744073709551614)
def n105 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n104
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n15
def n107 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n106 n43
def n108 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n105 n107
def n109 : SymTerm := .const (18446744073709551613)
def n110 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n109
def n111 : SymTerm := .const (3)
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n111
def n113 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n112 n43
def n114 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n110 n113
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n47 n29
def n116 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n101 n61
def n117 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n116 n15
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n117
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n101 n75
def n120 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n119 n15
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n120
def n122 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n101 n89
def n123 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n122 n15
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n87 n123
def n125 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n47 n1
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n106 n61
def n127 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n126 n15
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n127
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n106 n75
def n130 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n129 n15
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n130
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n106 n89
def n133 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n132 n15
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n87 n133
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n47 n48
def n136 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n112 n61
def n137 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n136 n15
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n137
def n139 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n112 n75
def n140 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n139 n15
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n140
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n112 n89
def n143 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n142 n15
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n87 n143

def vecW (tt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n51, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n64) (.app1 (Fn1.initCell Width.w32) n78) (.app1 (Fn1.initCell Width.w32) n92)⟩, ⟨n10, n52, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n66) (.app1 (Fn1.initCell Width.w32) n80) (.app1 (Fn1.initCell Width.w32) n94)⟩, ⟨n10, n53, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n67) (.app1 (Fn1.initCell Width.w32) n81) (.app1 (Fn1.initCell Width.w32) n95)⟩, ⟨n10, n54, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n68) (.app1 (Fn1.initCell Width.w32) n82) (.app1 (Fn1.initCell Width.w32) n96)⟩]
def vecR : List SymGlobalRead := [⟨n10, n64, Width.w32⟩, ⟨n10, n66, Width.w32⟩, ⟨n10, n67, Width.w32⟩, ⟨n10, n68, Width.w32⟩, ⟨n10, n78, Width.w32⟩, ⟨n10, n80, Width.w32⟩, ⟨n10, n81, Width.w32⟩, ⟨n10, n82, Width.w32⟩, ⟨n10, n92, Width.w32⟩, ⟨n10, n94, Width.w32⟩, ⟨n10, n95, Width.w32⟩, ⟨n10, n96, Width.w32⟩]
def vecB : List SymStvBase := [⟨n51, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW (tt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n47, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n64) (.app1 (Fn1.initCell Width.w32) n78) (.app1 (Fn1.initCell Width.w32) n92)⟩, ⟨n10, n115, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n118) (.app1 (Fn1.initCell Width.w32) n121) (.app1 (Fn1.initCell Width.w32) n124)⟩, ⟨n10, n125, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n128) (.app1 (Fn1.initCell Width.w32) n131) (.app1 (Fn1.initCell Width.w32) n134)⟩, ⟨n10, n135, Width.w32, tt (.app1 (Fn1.initCell Width.w32) n138) (.app1 (Fn1.initCell Width.w32) n141) (.app1 (Fn1.initCell Width.w32) n144)⟩]
def tailR : List SymGlobalRead := [⟨n10, n64, Width.w32⟩, ⟨n10, n78, Width.w32⟩, ⟨n10, n92, Width.w32⟩, ⟨n10, n118, Width.w32⟩, ⟨n10, n121, Width.w32⟩, ⟨n10, n124, Width.w32⟩, ⟨n10, n128, Width.w32⟩, ⟨n10, n131, Width.w32⟩, ⟨n10, n134, Width.w32⟩, ⟨n10, n138, Width.w32⟩, ⟨n10, n141, Width.w32⟩, ⟨n10, n144, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32S3.N
