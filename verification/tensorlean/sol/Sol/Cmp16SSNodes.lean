import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 comparison kernels' symbolic run with both inputs strided (vector width 8, bool output). Generated from the executor's output on the bf16 eq kernel by `Cmp16SSSymX.lean`, with each stored value written through the comparison `c`. `Cmp16SSPaths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.Cmp16SS.N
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
def n15 : SymTerm := .const (3)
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
def n32 : SymTerm := .const (61)
def n33 : SymTerm := .app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) n31 n32
def n34 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n33
def n35 : SymTerm := .const (18446744073709551608)
def n36 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n34 n35
def n37 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) n36 n29
def n38 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n17 n37
def n39 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n20
def n40 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n1
def n41 : SymTerm := .var (Var.param 24 (Width.w32))
def n42 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n41
def n43 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n40 n42
def n44 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n43
def n45 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n38
def n46 : SymTerm := .const (7)
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n45 n46
def n48 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n47 n35
def n49 : SymTerm := .const (4)
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n48 n49
def n51 : SymTerm := .var (Var.param 0 (Width.w64))
def n52 : SymTerm := .var (Var.param 40 (Width.w32))
def n53 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n52
def n54 : SymTerm := .const (2)
def n55 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n53 n54
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n51 n55
def n57 : SymTerm := .var (Var.param 52 (Width.w32))
def n58 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n57
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n38 n58
def n60 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n59 n10
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n60
def n62 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n57 n54
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n61 n62
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n62
def n65 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n62
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n65 n62
def n67 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n62
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n67 n62
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n62
def n70 : SymTerm := .var (Var.param 8 (Width.w64))
def n71 : SymTerm := .var (Var.param 44 (Width.w32))
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n71
def n73 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n72 n54
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n70 n73
def n75 : SymTerm := .var (Var.param 56 (Width.w32))
def n76 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n75
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n38 n76
def n78 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n77 n10
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n78
def n80 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n75 n54
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n79 n80
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n80
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n82 n80
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n83 n80
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n84 n80
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n85 n80
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n86 n80
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n38 n42
def n89 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n88
def n90 : SymTerm := .const (18446744073709551615)
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n90
def n92 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n10
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n92 n42
def n94 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n91 n93
def n95 : SymTerm := .const (18446744073709551614)
def n96 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n95
def n97 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n54
def n98 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n97 n42
def n99 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n96 n98
def n100 : SymTerm := .const (18446744073709551613)
def n101 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n100
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n15
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n102 n42
def n104 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n101 n103
def n105 : SymTerm := .const (18446744073709551612)
def n106 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n105
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n49
def n108 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n107 n42
def n109 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n106 n108
def n110 : SymTerm := .const (18446744073709551611)
def n111 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n110
def n112 : SymTerm := .const (5)
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n112
def n114 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n113 n42
def n115 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n111 n114
def n116 : SymTerm := .const (18446744073709551610)
def n117 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n116
def n118 : SymTerm := .const (6)
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n118
def n120 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n119 n42
def n121 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n117 n120
def n122 : SymTerm := .const (18446744073709551609)
def n123 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n122
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n46
def n125 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n124 n42
def n126 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n123 n125
def n127 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n10
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n92 n58
def n129 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n128 n10
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n129
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n92 n76
def n132 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n131 n10
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n132
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n54
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n97 n58
def n136 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n135 n10
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n136
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n97 n76
def n139 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n138 n10
def n140 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n139
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n15
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n102 n58
def n143 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n142 n10
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n143
def n145 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n102 n76
def n146 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n145 n10
def n147 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n146
def n148 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n49
def n149 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n107 n58
def n150 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n149 n10
def n151 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n150
def n152 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n107 n76
def n153 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n152 n10
def n154 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n153
def n155 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n112
def n156 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n113 n58
def n157 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n156 n10
def n158 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n157
def n159 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n113 n76
def n160 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n159 n10
def n161 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n160
def n162 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n118
def n163 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n119 n58
def n164 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n163 n10
def n165 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n164
def n166 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n119 n76
def n167 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n166 n10
def n168 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n167
def n169 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n45 n46
def n170 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n124 n58
def n171 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n170 n10
def n172 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n171
def n173 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n124 n76
def n174 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n173 n10
def n175 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n174
def n176 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n61
def n177 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n79
def n180 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n63
def n181 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n81
def n184 : SymTerm := .const (13120)
def n186 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n64
def n187 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n82
def n190 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n65
def n191 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n83
def n195 : SymTerm := .const (21520)
def n197 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n66
def n198 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n84
def n201 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n67
def n202 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n85
def n206 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n68
def n207 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n86
def n210 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n69
def n211 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n87
def n217 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n130
def n218 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n133
def n222 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n137
def n223 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n140
def n227 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n144
def n228 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n147
def n232 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n151
def n233 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n154
def n237 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n158
def n238 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n161
def n242 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n165
def n243 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n168
def n247 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n172
def n248 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n175

/-- The comparison `c` of `x` and `y` as 0 or 1 (`selp`). -/
def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) n10 n20
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 n184) (.app3 .prmt s2 s3 n184) n195
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

def vecW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n48, Width.w32, pack4 (selC c n176 n177) (selC c n180 n181) (selC c n186 n187) (selC c n190 n191)⟩, ⟨n10, n50, Width.w32, pack4 (selC c n197 n198) (selC c n201 n202) (selC c n206 n207) (selC c n210 n211)⟩]
def vecR : List SymGlobalRead := [⟨n10, n61, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n64, Width.w16⟩, ⟨n10, n65, Width.w16⟩, ⟨n10, n66, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n68, Width.w16⟩, ⟨n10, n69, Width.w16⟩, ⟨n10, n79, Width.w16⟩, ⟨n10, n81, Width.w16⟩, ⟨n10, n82, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n84, Width.w16⟩, ⟨n10, n85, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n87, Width.w16⟩]
def vecB : List SymStvBase := [⟨n48, Width.w32, 2⟩]
def vecG : List SymTerm := []
def tailW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n45, Width.w8, byteOf (selC c n176 n177)⟩, ⟨n10, n127, Width.w8, byteOf (selC c n217 n218)⟩, ⟨n10, n134, Width.w8, byteOf (selC c n222 n223)⟩, ⟨n10, n141, Width.w8, byteOf (selC c n227 n228)⟩, ⟨n10, n148, Width.w8, byteOf (selC c n232 n233)⟩, ⟨n10, n155, Width.w8, byteOf (selC c n237 n238)⟩, ⟨n10, n162, Width.w8, byteOf (selC c n242 n243)⟩, ⟨n10, n169, Width.w8, byteOf (selC c n247 n248)⟩]
def tailR : List SymGlobalRead := [⟨n10, n61, Width.w16⟩, ⟨n10, n79, Width.w16⟩, ⟨n10, n130, Width.w16⟩, ⟨n10, n133, Width.w16⟩, ⟨n10, n137, Width.w16⟩, ⟨n10, n140, Width.w16⟩, ⟨n10, n144, Width.w16⟩, ⟨n10, n147, Width.w16⟩, ⟨n10, n151, Width.w16⟩, ⟨n10, n154, Width.w16⟩, ⟨n10, n158, Width.w16⟩, ⟨n10, n161, Width.w16⟩, ⟨n10, n165, Width.w16⟩, ⟨n10, n168, Width.w16⟩, ⟨n10, n172, Width.w16⟩, ⟨n10, n175, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.Cmp16SS.N
