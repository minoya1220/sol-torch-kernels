import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 `where` kernels' symbolic run (vector width 8), as
the TensorLean fork's executor gives them (`T16WSymX.lean`, on the bf16 kernel; the fp16 kernel's PTX is
the same but for its name). The condition is a bool (one byte per element): the full window loads its
eight bytes as two 32-bit words and takes byte `j` with a byte permute, the tail loads byte `j` alone; the
tail's load of the chosen input is split by the fork's frontend into a branch between the two inputs'
loads. `T16WPaths.lean` checks the records against the executor. -/

namespace Sol.T16W.N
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
def n50 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n26 n49
def n51 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n48 n50
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n51 n41
def n53 : SymTerm := .const (7)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .var (Var.param 8 (Width.w64))
def n57 : SymTerm := .var (Var.param 52 (Width.w32))
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n57
def n59 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n58 n29
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n59
def n61 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n41 n10
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n60 n61
def n63 : SymTerm := .const (14)
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n62 n63
def n65 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n64 n20
def n66 : SymTerm := .var (Var.param 16 (Width.w64))
def n67 : SymTerm := .var (Var.param 56 (Width.w32))
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n67
def n69 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n68 n29
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n69
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n70 n61
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n71 n63
def n73 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n72 n20
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n61
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n63
def n76 : SymTerm := .const (18446744073709551600)
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n75 n76
def n78 : SymTerm := .const (4)
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n78
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n1
def n81 : SymTerm := .const (12)
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n77 n81
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n78
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n78
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n1
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n81
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n78
def n88 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n1
def n89 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n81
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n91 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n90
def n92 : SymTerm := .const (18446744073709551615)
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n92
def n94 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n94 n45
def n96 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n93 n95
def n97 : SymTerm := .const (18446744073709551614)
def n98 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n97
def n99 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n99 n45
def n101 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n98 n100
def n102 : SymTerm := .const (18446744073709551613)
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n102
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n105 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n104 n45
def n106 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n103 n105
def n107 : SymTerm := .const (18446744073709551612)
def n108 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n107
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n78
def n110 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n109 n45
def n111 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n108 n110
def n112 : SymTerm := .const (18446744073709551611)
def n113 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n112
def n114 : SymTerm := .const (5)
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n114
def n116 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n115 n45
def n117 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n113 n116
def n118 : SymTerm := .const (18446744073709551610)
def n119 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n118
def n120 : SymTerm := .const (6)
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n120
def n122 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n121 n45
def n123 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n119 n122
def n124 : SymTerm := .const (18446744073709551609)
def n125 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n124
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n53
def n127 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n126 n45
def n128 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n125 n127
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n29
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n10
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n29
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n29
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n78
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n29
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n120
def n136 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n15
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n120
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n120
def n139 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n1
def n140 : SymTerm := .const (10)
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n140
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n114
def n143 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n140
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n140
def n145 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n81
def n146 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n120
def n147 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n74 n63
def n148 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n149 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n63
def n150 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n71 n63
def n151 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n52
def n152 : SymTerm := .const (30576)
def n153 : SymTerm := .app3 (Fn3.prmt) n151 n20 n152
def n154 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n153
def n155 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n154 n20
def n156 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n71
def n157 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n156
def n158 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n62
def n159 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n158
def n160 : SymTerm := .app3 (Fn3.selp) n155 n157 n159
def n161 : SymTerm := .const (30577)
def n162 : SymTerm := .app3 (Fn3.prmt) n151 n20 n161
def n163 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n162
def n164 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n163 n20
def n165 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n156
def n166 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n158
def n167 : SymTerm := .app3 (Fn3.selp) n164 n165 n166
def n168 : SymTerm := .app2 (Fn2.packD (PackTy.b32)) n160 n167
def n169 : SymTerm := .const (30578)
def n170 : SymTerm := .app3 (Fn3.prmt) n151 n20 n169
def n171 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n170
def n172 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n171 n20
def n173 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n87
def n174 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n173
def n175 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n84
def n176 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n175
def n177 : SymTerm := .app3 (Fn3.selp) n172 n174 n176
def n178 : SymTerm := .const (30579)
def n179 : SymTerm := .app3 (Fn3.prmt) n151 n20 n178
def n180 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n179
def n181 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n180 n20
def n182 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n173
def n183 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n175
def n184 : SymTerm := .app3 (Fn3.selp) n181 n182 n183
def n185 : SymTerm := .app2 (Fn2.packD (PackTy.b32)) n177 n184
def n186 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n83
def n187 : SymTerm := .app3 (Fn3.prmt) n186 n20 n152
def n188 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n187
def n189 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n188 n20
def n190 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n88
def n191 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n190
def n192 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n85
def n193 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n192
def n194 : SymTerm := .app3 (Fn3.selp) n189 n191 n193
def n195 : SymTerm := .app3 (Fn3.prmt) n186 n20 n161
def n196 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n195
def n197 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n196 n20
def n198 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n190
def n199 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n192
def n200 : SymTerm := .app3 (Fn3.selp) n197 n198 n199
def n201 : SymTerm := .app2 (Fn2.packD (PackTy.b32)) n194 n200
def n202 : SymTerm := .app3 (Fn3.prmt) n186 n20 n169
def n203 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n202
def n204 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n203 n20
def n205 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n89
def n206 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n205
def n207 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n86
def n208 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n207
def n209 : SymTerm := .app3 (Fn3.selp) n204 n206 n208
def n210 : SymTerm := .app3 (Fn3.prmt) n186 n20 n178
def n211 : SymTerm := .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (CTy.int false (Width.w16)) (CTy.int false (Width.w32)) (Width.w16) (Width.w32)) n210
def n212 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n211 n20
def n213 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n205
def n214 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n207
def n215 : SymTerm := .app3 (Fn3.selp) n212 n213 n214
def n216 : SymTerm := .app2 (Fn2.packD (PackTy.b32)) n209 n215
def n217 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n52
def n218 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n217
def n219 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n218 n20
def n220 : SymTerm := .app1 (Fn1.pnot) n219
def n221 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n62
def n222 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n71
def n223 : SymTerm := .app3 (Fn3.selp) n220 n221 n222
def n224 : SymTerm := .app1 (Fn1.pnot) n220
def n225 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n130
def n226 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n225
def n227 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n226 n20
def n228 : SymTerm := .app1 (Fn1.pnot) n227
def n229 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n131
def n230 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n132
def n231 : SymTerm := .app3 (Fn3.selp) n228 n229 n230
def n232 : SymTerm := .app1 (Fn1.pnot) n228
def n233 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n134
def n234 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n233
def n235 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n234 n20
def n236 : SymTerm := .app1 (Fn1.pnot) n235
def n237 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n84
def n238 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n87
def n239 : SymTerm := .app3 (Fn3.selp) n236 n237 n238
def n240 : SymTerm := .app1 (Fn1.pnot) n236
def n241 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n136
def n242 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n241
def n243 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n242 n20
def n244 : SymTerm := .app1 (Fn1.pnot) n243
def n245 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n137
def n246 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n138
def n247 : SymTerm := .app3 (Fn3.selp) n244 n245 n246
def n248 : SymTerm := .app1 (Fn1.pnot) n244
def n249 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n83
def n250 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n249
def n251 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n250 n20
def n252 : SymTerm := .app1 (Fn1.pnot) n251
def n253 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n85
def n254 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n88
def n255 : SymTerm := .app3 (Fn3.selp) n252 n253 n254
def n256 : SymTerm := .app1 (Fn1.pnot) n252
def n257 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n142
def n258 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n257
def n259 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n258 n20
def n260 : SymTerm := .app1 (Fn1.pnot) n259
def n261 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n143
def n262 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n144
def n263 : SymTerm := .app3 (Fn3.selp) n260 n261 n262
def n264 : SymTerm := .app1 (Fn1.pnot) n260
def n265 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n146
def n266 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n265
def n267 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n266 n20
def n268 : SymTerm := .app1 (Fn1.pnot) n267
def n269 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n86
def n270 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n89
def n271 : SymTerm := .app3 (Fn3.selp) n268 n269 n270
def n272 : SymTerm := .app1 (Fn1.pnot) n268
def n273 : SymTerm := .app1 (Fn1.initCell (Width.w8)) n148
def n274 : SymTerm := .app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) n273
def n275 : SymTerm := .app2 (Fn2.setp (Cmp.eq) { basic := Basic.b, width := Width.w16 }) n274 n20
def n276 : SymTerm := .app1 (Fn1.pnot) n275
def n277 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n149
def n278 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n150
def n279 : SymTerm := .app3 (Fn3.selp) n276 n277 n278
def n280 : SymTerm := .app1 (Fn1.pnot) n276

def vecW : List SymGlobalWrite := [⟨n10, n77, Width.w32, n168⟩, ⟨n10, n79, Width.w32, n185⟩, ⟨n10, n80, Width.w32, n201⟩, ⟨n10, n82, Width.w32, n216⟩]
def vecR : List SymGlobalRead := [⟨n10, n52, Width.w32⟩, ⟨n10, n83, Width.w32⟩, ⟨n10, n62, Width.w32⟩, ⟨n10, n84, Width.w32⟩, ⟨n10, n85, Width.w32⟩, ⟨n10, n86, Width.w32⟩, ⟨n10, n71, Width.w32⟩, ⟨n10, n87, Width.w32⟩, ⟨n10, n88, Width.w32⟩, ⟨n10, n89, Width.w32⟩]
def vecB : List SymStvBase := [⟨n77, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW : List SymGlobalWrite := [⟨n10, n74, Width.w16, n223⟩, ⟨n10, n129, Width.w16, n231⟩, ⟨n10, n133, Width.w16, n239⟩, ⟨n10, n135, Width.w16, n247⟩, ⟨n10, n139, Width.w16, n255⟩, ⟨n10, n141, Width.w16, n263⟩, ⟨n10, n145, Width.w16, n271⟩, ⟨n10, n147, Width.w16, n279⟩]
def tailR : List SymGlobalRead := [⟨n10, n52, Width.w8⟩, ⟨n220, n62, Width.w16⟩, ⟨n224, n71, Width.w16⟩, ⟨n10, n130, Width.w8⟩, ⟨n228, n131, Width.w16⟩, ⟨n232, n132, Width.w16⟩, ⟨n10, n134, Width.w8⟩, ⟨n236, n84, Width.w16⟩, ⟨n240, n87, Width.w16⟩, ⟨n10, n136, Width.w8⟩, ⟨n244, n137, Width.w16⟩, ⟨n248, n138, Width.w16⟩, ⟨n10, n83, Width.w8⟩, ⟨n252, n85, Width.w16⟩, ⟨n256, n88, Width.w16⟩, ⟨n10, n142, Width.w8⟩, ⟨n260, n143, Width.w16⟩, ⟨n264, n144, Width.w16⟩, ⟨n10, n146, Width.w8⟩, ⟨n268, n86, Width.w16⟩, ⟨n272, n89, Width.w16⟩, ⟨n10, n148, Width.w8⟩, ⟨n276, n149, Width.w16⟩, ⟨n280, n150, Width.w16⟩]
def tailG : List SymTerm := [n220, n228, n236, n244, n252, n260, n268, n276]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.T16W.N
