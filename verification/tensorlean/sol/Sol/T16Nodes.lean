import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 three-input kernels' symbolic run (vector width 8, inputs contiguous along the row). Generated from the executor's output on the bf16 clamp kernel by `T16SymX.lean`, with each stored value written as the value function `vt` of the three inputs' 32-bit words (full window) or `ut` of their 16-bit elements (tail). `T16Paths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.T16.N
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
def n15 : SymTerm := .const (3)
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
def n44 : SymTerm := .var (Var.param 32 (Width.w32))
def n45 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n44
def n46 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n43 n45
def n47 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n46
def n48 : SymTerm := .var (Var.param 0 (Width.w64))
def n49 : SymTerm := .var (Var.param 48 (Width.w32))
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n49
def n51 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n50 n29
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n48 n51
def n53 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n41 n10
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n52 n53
def n55 : SymTerm := .const (14)
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n54 n55
def n57 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n56 n20
def n58 : SymTerm := .var (Var.param 8 (Width.w64))
def n59 : SymTerm := .var (Var.param 52 (Width.w32))
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n59
def n61 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n60 n29
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n58 n61
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n62 n53
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n63 n55
def n65 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n64 n20
def n66 : SymTerm := .var (Var.param 16 (Width.w64))
def n67 : SymTerm := .var (Var.param 56 (Width.w32))
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n67
def n69 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n68 n29
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n69
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n70 n53
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n71 n55
def n73 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n72 n20
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n53
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n55
def n76 : SymTerm := .const (18446744073709551600)
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n75 n76
def n78 : SymTerm := .const (4)
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n78
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n1
def n81 : SymTerm := .const (12)
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n81
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n78
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n1
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n81
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n78
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n1
def n88 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n81
def n89 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n78
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n1
def n91 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n81
def n92 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n93 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n92
def n94 : SymTerm := .const (18446744073709551615)
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n94
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n96 n45
def n98 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n95 n97
def n99 : SymTerm := .const (18446744073709551614)
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n99
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n102 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n101 n45
def n103 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n100 n102
def n104 : SymTerm := .const (18446744073709551613)
def n105 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n104
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n107 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n106 n45
def n108 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n105 n107
def n109 : SymTerm := .const (18446744073709551612)
def n110 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n109
def n111 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n78
def n112 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n111 n45
def n113 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n110 n112
def n114 : SymTerm := .const (18446744073709551611)
def n115 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n114
def n116 : SymTerm := .const (5)
def n117 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n116
def n118 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n117 n45
def n119 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n115 n118
def n120 : SymTerm := .const (18446744073709551610)
def n121 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n120
def n122 : SymTerm := .const (6)
def n123 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n122
def n124 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n123 n45
def n125 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n121 n124
def n126 : SymTerm := .const (18446744073709551609)
def n127 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n126
def n128 : SymTerm := .const (7)
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n128
def n130 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n129 n45
def n131 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n127 n130
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n29
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n29
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n29
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n29
def n136 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n78
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n122
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n122
def n139 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n122
def n140 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n122
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n1
def n142 : SymTerm := .const (10)
def n143 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n142
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n142
def n145 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n142
def n146 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n142
def n147 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n81
def n148 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n55
def n149 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n55
def n150 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n55
def n151 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n55
def vecW (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n77, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n54) (.app1 (Fn1.initCell Width.w32) n63) (.app1 (Fn1.initCell Width.w32) n71)⟩, ⟨n10, n79, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n83) (.app1 (Fn1.initCell Width.w32) n86) (.app1 (Fn1.initCell Width.w32) n89)⟩, ⟨n10, n80, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n84) (.app1 (Fn1.initCell Width.w32) n87) (.app1 (Fn1.initCell Width.w32) n90)⟩, ⟨n10, n82, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n85) (.app1 (Fn1.initCell Width.w32) n88) (.app1 (Fn1.initCell Width.w32) n91)⟩]
def vecR : List SymGlobalRead := [⟨n10, n54, Width.w32⟩, ⟨n10, n83, Width.w32⟩, ⟨n10, n84, Width.w32⟩, ⟨n10, n85, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n86, Width.w32⟩, ⟨n10, n87, Width.w32⟩, ⟨n10, n88, Width.w32⟩, ⟨n10, n71, Width.w32⟩, ⟨n10, n89, Width.w32⟩, ⟨n10, n90, Width.w32⟩, ⟨n10, n91, Width.w32⟩]
def vecB : List SymStvBase := [⟨n77, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tail0W : List SymGlobalWrite := []
def tail0R : List SymGlobalRead := []
def tail0B : List SymStvBase := []
def tail0G : List SymTerm := []
def tail1W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩]
def tail1R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩]
def tail1B : List SymStvBase := []
def tail1G : List SymTerm := []
def tail2W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩]
def tail2R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩]
def tail2B : List SymStvBase := []
def tail2G : List SymTerm := []
def tail3W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩, ⟨n10, n136, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n83) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n89)⟩]
def tail3R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n89, Width.w16⟩]
def tail3B : List SymStvBase := []
def tail3G : List SymTerm := []
def tail4W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩, ⟨n10, n136, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n83) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n89)⟩, ⟨n10, n137, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n138) (.app1 (Fn1.initCell Width.w16) n139) (.app1 (Fn1.initCell Width.w16) n140)⟩]
def tail4R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n89, Width.w16⟩, ⟨n10, n138, Width.w16⟩, ⟨n10, n139, Width.w16⟩, ⟨n10, n140, Width.w16⟩]
def tail4B : List SymStvBase := []
def tail4G : List SymTerm := []
def tail5W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩, ⟨n10, n136, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n83) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n89)⟩, ⟨n10, n137, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n138) (.app1 (Fn1.initCell Width.w16) n139) (.app1 (Fn1.initCell Width.w16) n140)⟩, ⟨n10, n141, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n84) (.app1 (Fn1.initCell Width.w16) n87) (.app1 (Fn1.initCell Width.w16) n90)⟩]
def tail5R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n89, Width.w16⟩, ⟨n10, n138, Width.w16⟩, ⟨n10, n139, Width.w16⟩, ⟨n10, n140, Width.w16⟩, ⟨n10, n84, Width.w16⟩, ⟨n10, n87, Width.w16⟩, ⟨n10, n90, Width.w16⟩]
def tail5B : List SymStvBase := []
def tail5G : List SymTerm := []
def tail6W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩, ⟨n10, n136, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n83) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n89)⟩, ⟨n10, n137, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n138) (.app1 (Fn1.initCell Width.w16) n139) (.app1 (Fn1.initCell Width.w16) n140)⟩, ⟨n10, n141, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n84) (.app1 (Fn1.initCell Width.w16) n87) (.app1 (Fn1.initCell Width.w16) n90)⟩, ⟨n10, n143, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n144) (.app1 (Fn1.initCell Width.w16) n145) (.app1 (Fn1.initCell Width.w16) n146)⟩]
def tail6R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n89, Width.w16⟩, ⟨n10, n138, Width.w16⟩, ⟨n10, n139, Width.w16⟩, ⟨n10, n140, Width.w16⟩, ⟨n10, n84, Width.w16⟩, ⟨n10, n87, Width.w16⟩, ⟨n10, n90, Width.w16⟩, ⟨n10, n144, Width.w16⟩, ⟨n10, n145, Width.w16⟩, ⟨n10, n146, Width.w16⟩]
def tail6B : List SymStvBase := []
def tail6G : List SymTerm := []
def tail7W (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n74, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63) (.app1 (Fn1.initCell Width.w16) n71)⟩, ⟨n10, n132, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n133) (.app1 (Fn1.initCell Width.w16) n134) (.app1 (Fn1.initCell Width.w16) n135)⟩, ⟨n10, n136, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n83) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n89)⟩, ⟨n10, n137, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n138) (.app1 (Fn1.initCell Width.w16) n139) (.app1 (Fn1.initCell Width.w16) n140)⟩, ⟨n10, n141, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n84) (.app1 (Fn1.initCell Width.w16) n87) (.app1 (Fn1.initCell Width.w16) n90)⟩, ⟨n10, n143, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n144) (.app1 (Fn1.initCell Width.w16) n145) (.app1 (Fn1.initCell Width.w16) n146)⟩, ⟨n10, n147, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n85) (.app1 (Fn1.initCell Width.w16) n88) (.app1 (Fn1.initCell Width.w16) n91)⟩]
def tail7R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n134, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n89, Width.w16⟩, ⟨n10, n138, Width.w16⟩, ⟨n10, n139, Width.w16⟩, ⟨n10, n140, Width.w16⟩, ⟨n10, n84, Width.w16⟩, ⟨n10, n87, Width.w16⟩, ⟨n10, n90, Width.w16⟩, ⟨n10, n144, Width.w16⟩, ⟨n10, n145, Width.w16⟩, ⟨n10, n146, Width.w16⟩, ⟨n10, n85, Width.w16⟩, ⟨n10, n88, Width.w16⟩, ⟨n10, n91, Width.w16⟩]
def tail7B : List SymStvBase := []
def tail7G : List SymTerm := []
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.T16.N
