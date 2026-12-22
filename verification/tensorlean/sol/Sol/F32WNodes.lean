import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 `where` kernel's symbolic run (vector width 4), as the
TensorLean fork's executor gives them (`F32WSymX.lean`). The condition is a bool (one byte per element):
the full window loads its four bytes as one 32-bit word and takes byte `j` with a byte permute, the tail
loads byte `j` alone; the tail's load of the chosen input is split by the fork's frontend into a branch
between the two inputs' loads, so its reads carry the condition as their guard and the branch's condition
is left as a guard of the run. `F32WPaths.lean` checks the records against the executor. -/

namespace Sol.F32W.N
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
def n46 : SymTerm := .var (Var.param 0 (Width.w64))
def n47 : SymTerm := .var (Var.param 48 (Width.w32))
def n48 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n26 n47
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n48
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n49 n39
def n51 : SymTerm := .const (3)
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n50 n51
def n53 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n52 n20
def n54 : SymTerm := .var (Var.param 8 (Width.w64))
def n55 : SymTerm := .var (Var.param 52 (Width.w32))
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n55
def n57 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n56 n29
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n57
def n59 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n39 n15
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n58 n59
def n61 : SymTerm := .const (12)
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n60 n61
def n63 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n62 n20
def n64 : SymTerm := .var (Var.param 16 (Width.w64))
def n65 : SymTerm := .var (Var.param 56 (Width.w32))
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n65
def n67 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n66 n29
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n67
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n59
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n69 n61
def n71 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n70 n20
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n59
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n72 n61
def n74 : SymTerm := .const (18446744073709551600)
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n73 n74
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n29
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n1
def n78 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n61
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n60 n1
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n1
def n81 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n39 n43
def n82 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n81
def n83 : SymTerm := .const (18446744073709551615)
def n84 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n83
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n10
def n86 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n85 n43
def n87 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n84 n86
def n88 : SymTerm := .const (18446744073709551614)
def n89 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n88
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n15
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n90 n43
def n92 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n89 n91
def n93 : SymTerm := .const (18446744073709551613)
def n94 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n93
def n95 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n51
def n96 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n95 n43
def n97 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n94 n96
def n98 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n29
def n99 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n50 n10
def n100 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n60 n29
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n29
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n1
def n103 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n50 n15
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n61
def n105 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n50 n51
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n60 n61
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n61
def n108 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n50
def n109 : SymTerm := .const (30576)
def n110 : SymTerm := .app3 (Fn3.prmt) n108 n20 n109
def n111 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n110
def n112 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n111 n20
def n113 : SymTerm := .app1 (Fn1.initCell (Width.w64)) n69
def n114 : SymTerm := .app1 (Fn1.lo (PackTy.b64)) n113
def n115 : SymTerm := .app1 (Fn1.initCell (Width.w64)) n60
def n116 : SymTerm := .app1 (Fn1.lo (PackTy.b64)) n115
def n117 : SymTerm := .app3 (Fn3.selp) n112 n114 n116
def n118 : SymTerm := .const (30577)
def n119 : SymTerm := .app3 (Fn3.prmt) n108 n20 n118
def n120 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n119
def n121 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n120 n20
def n122 : SymTerm := .app1 (Fn1.hi (PackTy.b64)) n113
def n123 : SymTerm := .app1 (Fn1.hi (PackTy.b64)) n115
def n124 : SymTerm := .app3 (Fn3.selp) n121 n122 n123
def n125 : SymTerm := .const (30578)
def n126 : SymTerm := .app3 (Fn3.prmt) n108 n20 n125
def n127 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n126
def n128 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n127 n20
def n129 : SymTerm := .app1 (Fn1.initCell (Width.w64)) n80
def n130 : SymTerm := .app1 (Fn1.lo (PackTy.b64)) n129
def n131 : SymTerm := .app1 (Fn1.initCell (Width.w64)) n79
def n132 : SymTerm := .app1 (Fn1.lo (PackTy.b64)) n131
def n133 : SymTerm := .app3 (Fn3.selp) n128 n130 n132
def n134 : SymTerm := .const (30579)
def n135 : SymTerm := .app3 (Fn3.prmt) n108 n20 n134
def n136 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n135
def n137 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n136 n20
def n138 : SymTerm := .app1 (Fn1.hi (PackTy.b64)) n129
def n139 : SymTerm := .app1 (Fn1.hi (PackTy.b64)) n131
def n140 : SymTerm := .app3 (Fn3.selp) n137 n138 n139
def n141 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n50
def n142 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n141
def n143 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n142 n20
def n144 : SymTerm := .app1 (Fn1.pnot) n143
def n145 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n60
def n146 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n69
def n147 : SymTerm := .app3 (Fn3.selp) n144 n145 n146
def n148 : SymTerm := .app1 (Fn1.pnot) n144
def n149 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n99
def n150 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n149
def n151 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n150 n20
def n152 : SymTerm := .app1 (Fn1.pnot) n151
def n153 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n100
def n154 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n101
def n155 : SymTerm := .app3 (Fn3.selp) n152 n153 n154
def n156 : SymTerm := .app1 (Fn1.pnot) n152
def n157 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n103
def n158 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n157
def n159 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n158 n20
def n160 : SymTerm := .app1 (Fn1.pnot) n159
def n161 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n79
def n162 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n80
def n163 : SymTerm := .app3 (Fn3.selp) n160 n161 n162
def n164 : SymTerm := .app1 (Fn1.pnot) n160
def n165 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n105
def n166 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n165
def n167 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n166 n20
def n168 : SymTerm := .app1 (Fn1.pnot) n167
def n169 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n106
def n170 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n107
def n171 : SymTerm := .app3 (Fn3.selp) n168 n169 n170
def n172 : SymTerm := .app1 (Fn1.pnot) n168

def vecW : List SymGlobalWrite := [⟨n10, n75, Width.w32, n117⟩, ⟨n10, n76, Width.w32, n124⟩, ⟨n10, n77, Width.w32, n133⟩, ⟨n10, n78, Width.w32, n140⟩]
def vecR : List SymGlobalRead := [⟨n10, n50, Width.w32⟩, ⟨n10, n60, Width.w64⟩, ⟨n10, n79, Width.w64⟩, ⟨n10, n69, Width.w64⟩, ⟨n10, n80, Width.w64⟩]
def vecB : List SymStvBase := [⟨n75, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW : List SymGlobalWrite := [⟨n10, n72, Width.w32, n147⟩, ⟨n10, n98, Width.w32, n155⟩, ⟨n10, n102, Width.w32, n163⟩, ⟨n10, n104, Width.w32, n171⟩]
def tailR : List SymGlobalRead := [⟨n10, n50, Width.w8⟩, ⟨n144, n60, Width.w32⟩, ⟨n148, n69, Width.w32⟩, ⟨n10, n99, Width.w8⟩, ⟨n152, n100, Width.w32⟩, ⟨n156, n101, Width.w32⟩, ⟨n10, n103, Width.w8⟩, ⟨n160, n79, Width.w32⟩, ⟨n164, n80, Width.w32⟩, ⟨n10, n105, Width.w8⟩, ⟨n168, n106, Width.w32⟩, ⟨n172, n107, Width.w32⟩]
def tailG : List SymTerm := [n144, n152, n160, n168]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32W.N
