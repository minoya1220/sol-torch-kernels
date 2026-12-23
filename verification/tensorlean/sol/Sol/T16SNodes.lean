import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the 16-bit (bf16 or fp16) three-input elementwise kernel whose inputs
all have an arbitrary row stride (`row_steps = (None, None, None)`), read off TensorLean's executor (the
fork) on the bf16 clamp kernel by `T16SSymX.lean`. The stored values are parameters: `ut` of the three
input elements in a tail window, and `ht` of the six input elements behind each 32-bit store of a full
window. `T16SPaths.lean` checks the records against the executor. -/

namespace Sol.T16S.N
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
def n48 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n41 n10
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n48
def n50 : SymTerm := .const (14)
def n51 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n49 n50
def n52 : SymTerm := .const (18446744073709551600)
def n53 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n51 n52
def n54 : SymTerm := .const (4)
def n55 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n53 n54
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n53 n1
def n57 : SymTerm := .const (12)
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n53 n57
def n59 : SymTerm := .var (Var.param 0 (Width.w64))
def n60 : SymTerm := .var (Var.param 48 (Width.w32))
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n60
def n62 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n61 n29
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n62
def n64 : SymTerm := .var (Var.param 64 (Width.w32))
def n65 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n64
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n41 n65
def n67 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n66 n10
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n67
def n69 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n64 n29
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n69
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n70 n69
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n71 n69
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n72 n69
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n69
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n69
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n75 n69
def n77 : SymTerm := .var (Var.param 8 (Width.w64))
def n78 : SymTerm := .var (Var.param 52 (Width.w32))
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n78
def n80 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n79 n29
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n77 n80
def n82 : SymTerm := .var (Var.param 68 (Width.w32))
def n83 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n82
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n41 n83
def n85 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n84 n10
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n85
def n87 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n82 n29
def n88 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n86 n87
def n89 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n88 n87
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n89 n87
def n91 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n90 n87
def n92 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n91 n87
def n93 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n92 n87
def n94 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n93 n87
def n95 : SymTerm := .var (Var.param 16 (Width.w64))
def n96 : SymTerm := .var (Var.param 56 (Width.w32))
def n97 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n96
def n98 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n97 n29
def n99 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n95 n98
def n100 : SymTerm := .var (Var.param 72 (Width.w32))
def n101 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n100
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n41 n101
def n103 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n102 n10
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n103
def n105 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n100 n29
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n104 n105
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n106 n105
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n107 n105
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n108 n105
def n110 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n109 n105
def n111 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n110 n105
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n111 n105
def n113 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n114 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n113
def n115 : SymTerm := .const (18446744073709551615)
def n116 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n115
def n117 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n118 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n117 n45
def n119 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n116 n118
def n120 : SymTerm := .const (18446744073709551614)
def n121 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n120
def n122 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n123 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n122 n45
def n124 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n121 n123
def n125 : SymTerm := .const (18446744073709551613)
def n126 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n125
def n127 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n128 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n127 n45
def n129 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n126 n128
def n130 : SymTerm := .const (18446744073709551612)
def n131 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n130
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n54
def n133 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n132 n45
def n134 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n131 n133
def n135 : SymTerm := .const (18446744073709551611)
def n136 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n135
def n137 : SymTerm := .const (5)
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n137
def n139 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n138 n45
def n140 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n136 n139
def n141 : SymTerm := .const (18446744073709551610)
def n142 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n141
def n143 : SymTerm := .const (6)
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n143
def n145 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n144 n45
def n146 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n142 n145
def n147 : SymTerm := .const (18446744073709551609)
def n148 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n147
def n149 : SymTerm := .const (7)
def n150 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n149
def n151 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n150 n45
def n152 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n148 n151
def n153 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n29
def n154 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n117 n65
def n155 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n154 n10
def n156 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n155
def n157 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n117 n83
def n158 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n157 n10
def n159 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n158
def n160 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n117 n101
def n161 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n160 n10
def n162 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n161
def n163 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n54
def n164 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n122 n65
def n165 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n164 n10
def n166 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n165
def n167 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n122 n83
def n168 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n167 n10
def n169 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n168
def n170 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n122 n101
def n171 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n170 n10
def n172 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n171
def n173 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n143
def n174 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n127 n65
def n175 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n174 n10
def n176 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n175
def n177 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n127 n83
def n178 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n177 n10
def n179 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n178
def n180 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n127 n101
def n181 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n180 n10
def n182 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n181
def n183 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n1
def n184 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n132 n65
def n185 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n184 n10
def n186 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n185
def n187 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n132 n83
def n188 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n187 n10
def n189 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n188
def n190 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n132 n101
def n191 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n190 n10
def n192 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n191
def n193 : SymTerm := .const (10)
def n194 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n193
def n195 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n138 n65
def n196 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n195 n10
def n197 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n196
def n198 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n138 n83
def n199 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n198 n10
def n200 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n199
def n201 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n138 n101
def n202 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n201 n10
def n203 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n202
def n204 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n57
def n205 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n144 n65
def n206 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n205 n10
def n207 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n206
def n208 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n144 n83
def n209 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n208 n10
def n210 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n209
def n211 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n144 n101
def n212 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n211 n10
def n213 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n212
def n214 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n50
def n215 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n150 n65
def n216 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n215 n10
def n217 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n216
def n218 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n150 n83
def n219 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n218 n10
def n220 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n219
def n221 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n150 n101
def n222 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n221 n10
def n223 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n99 n222
def vecW (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n53, Width.w32, ht (.app1 (Fn1.initCell Width.w16) n68) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n104) (.app1 (Fn1.initCell Width.w16) n70) (.app1 (Fn1.initCell Width.w16) n88) (.app1 (Fn1.initCell Width.w16) n106)⟩,
   ⟨n10, n55, Width.w32, ht (.app1 (Fn1.initCell Width.w16) n71) (.app1 (Fn1.initCell Width.w16) n89) (.app1 (Fn1.initCell Width.w16) n107) (.app1 (Fn1.initCell Width.w16) n72) (.app1 (Fn1.initCell Width.w16) n90) (.app1 (Fn1.initCell Width.w16) n108)⟩,
   ⟨n10, n56, Width.w32, ht (.app1 (Fn1.initCell Width.w16) n73) (.app1 (Fn1.initCell Width.w16) n91) (.app1 (Fn1.initCell Width.w16) n109) (.app1 (Fn1.initCell Width.w16) n74) (.app1 (Fn1.initCell Width.w16) n92) (.app1 (Fn1.initCell Width.w16) n110)⟩,
   ⟨n10, n58, Width.w32, ht (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n93) (.app1 (Fn1.initCell Width.w16) n111) (.app1 (Fn1.initCell Width.w16) n76) (.app1 (Fn1.initCell Width.w16) n94) (.app1 (Fn1.initCell Width.w16) n112)⟩]
def vecR : List SymGlobalRead := [⟨n10, n68, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n72, Width.w16⟩, ⟨n10, n73, Width.w16⟩, ⟨n10, n74, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n88, Width.w16⟩, ⟨n10, n89, Width.w16⟩, ⟨n10, n90, Width.w16⟩, ⟨n10, n91, Width.w16⟩, ⟨n10, n92, Width.w16⟩, ⟨n10, n93, Width.w16⟩, ⟨n10, n94, Width.w16⟩, ⟨n10, n104, Width.w16⟩, ⟨n10, n106, Width.w16⟩, ⟨n10, n107, Width.w16⟩, ⟨n10, n108, Width.w16⟩, ⟨n10, n109, Width.w16⟩, ⟨n10, n110, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n112, Width.w16⟩]
def vecB : List SymStvBase := [⟨n53, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tail7W (ut : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n49, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n68) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n104)⟩,
   ⟨n10, n153, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n156) (.app1 (Fn1.initCell Width.w16) n159) (.app1 (Fn1.initCell Width.w16) n162)⟩,
   ⟨n10, n163, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n166) (.app1 (Fn1.initCell Width.w16) n169) (.app1 (Fn1.initCell Width.w16) n172)⟩,
   ⟨n10, n173, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n176) (.app1 (Fn1.initCell Width.w16) n179) (.app1 (Fn1.initCell Width.w16) n182)⟩,
   ⟨n10, n183, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n186) (.app1 (Fn1.initCell Width.w16) n189) (.app1 (Fn1.initCell Width.w16) n192)⟩,
   ⟨n10, n194, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n197) (.app1 (Fn1.initCell Width.w16) n200) (.app1 (Fn1.initCell Width.w16) n203)⟩,
   ⟨n10, n204, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n207) (.app1 (Fn1.initCell Width.w16) n210) (.app1 (Fn1.initCell Width.w16) n213)⟩]
def tail7R : List SymGlobalRead := [⟨n10, n68, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n104, Width.w16⟩, ⟨n10, n156, Width.w16⟩, ⟨n10, n159, Width.w16⟩, ⟨n10, n162, Width.w16⟩, ⟨n10, n166, Width.w16⟩, ⟨n10, n169, Width.w16⟩, ⟨n10, n172, Width.w16⟩, ⟨n10, n176, Width.w16⟩, ⟨n10, n179, Width.w16⟩, ⟨n10, n182, Width.w16⟩, ⟨n10, n186, Width.w16⟩, ⟨n10, n189, Width.w16⟩, ⟨n10, n192, Width.w16⟩, ⟨n10, n197, Width.w16⟩, ⟨n10, n200, Width.w16⟩, ⟨n10, n203, Width.w16⟩, ⟨n10, n207, Width.w16⟩, ⟨n10, n210, Width.w16⟩, ⟨n10, n213, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.T16S.N
