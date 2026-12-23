import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 comparison kernels' symbolic run with the first input strided and the second contiguous (vector width 8, bool output). Generated from the executor's output on the bf16 eq kernel by `Cmp16NxSymX.lean`, with each stored value written through the comparison `c`. `Cmp16NxPaths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.Cmp16Nx.N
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
def n45 : SymTerm := .var (Var.param 8 (Width.w64))
def n46 : SymTerm := .var (Var.param 44 (Width.w32))
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n46
def n48 : SymTerm := .const (2)
def n49 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n47 n48
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n45 n49
def n51 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n38 n10
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n51
def n53 : SymTerm := .const (14)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n38
def n57 : SymTerm := .const (7)
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n57
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n58 n35
def n60 : SymTerm := .const (4)
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n60
def n62 : SymTerm := .var (Var.param 0 (Width.w64))
def n63 : SymTerm := .var (Var.param 40 (Width.w32))
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n63
def n65 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n64 n48
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n62 n65
def n67 : SymTerm := .var (Var.param 52 (Width.w32))
def n68 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n67
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n38 n68
def n70 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n69 n10
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n70
def n72 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n67 n48
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n71 n72
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n72
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n72
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n75 n72
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n76 n72
def n78 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n77 n72
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n78 n72
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n60
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n82 : SymTerm := .const (12)
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n82
def n84 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n38 n42
def n85 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n84
def n86 : SymTerm := .const (18446744073709551615)
def n87 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n86
def n88 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n10
def n89 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n88 n42
def n90 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n87 n89
def n91 : SymTerm := .const (18446744073709551614)
def n92 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n91
def n93 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n48
def n94 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n93 n42
def n95 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n92 n94
def n96 : SymTerm := .const (18446744073709551613)
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n96
def n98 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n15
def n99 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n98 n42
def n100 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n97 n99
def n101 : SymTerm := .const (18446744073709551612)
def n102 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n101
def n103 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n60
def n104 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n103 n42
def n105 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n102 n104
def n106 : SymTerm := .const (18446744073709551611)
def n107 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n106
def n108 : SymTerm := .const (5)
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n108
def n110 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n109 n42
def n111 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n107 n110
def n112 : SymTerm := .const (18446744073709551610)
def n113 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n112
def n114 : SymTerm := .const (6)
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n114
def n116 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n115 n42
def n117 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n113 n116
def n118 : SymTerm := .const (18446744073709551609)
def n119 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n118
def n120 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n57
def n121 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n120 n42
def n122 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n119 n121
def n123 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n10
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n88 n68
def n125 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n124 n10
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n125
def n127 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n48
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n48
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n93 n68
def n130 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n129 n10
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n130
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n15
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n98 n68
def n134 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n133 n10
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n134
def n136 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n114
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n60
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n103 n68
def n139 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n138 n10
def n140 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n139
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n108
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n109 n68
def n143 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n142 n10
def n144 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n143
def n145 : SymTerm := .const (10)
def n146 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n145
def n147 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n114
def n148 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n115 n68
def n149 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n148 n10
def n150 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n149
def n151 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n57
def n152 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n120 n68
def n153 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n152 n10
def n154 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n153
def n155 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n156 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n71
def n157 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n52
def n158 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n157
def n161 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n73
def n162 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n157
def n165 : SymTerm := .const (13120)
def n167 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n74
def n168 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n80
def n169 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n168
def n172 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n75
def n173 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n168
def n177 : SymTerm := .const (21520)
def n179 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n76
def n180 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n81
def n181 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n180
def n184 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n77
def n185 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n180
def n189 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n78
def n190 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n83
def n191 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n190
def n194 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n79
def n195 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n190
def n200 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n52
def n204 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n126
def n205 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n127
def n209 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n131
def n210 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n80
def n214 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n135
def n215 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n136
def n219 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n140
def n220 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n81
def n224 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n144
def n225 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n146
def n229 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n150
def n230 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n83
def n234 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n154
def n235 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n155

/-- The comparison `c` of `x` and `y` as 0 or 1 (`selp`). -/
def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) n10 n20
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 n165) (.app3 .prmt s2 s3 n165) n177
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

def vecW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n59, Width.w32, pack4 (selC c n156 n158) (selC c n161 n162) (selC c n167 n169) (selC c n172 n173)⟩, ⟨n10, n61, Width.w32, pack4 (selC c n179 n181) (selC c n184 n185) (selC c n189 n191) (selC c n194 n195)⟩]
def vecR : List SymGlobalRead := [⟨n10, n71, Width.w16⟩, ⟨n10, n73, Width.w16⟩, ⟨n10, n74, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n77, Width.w16⟩, ⟨n10, n78, Width.w16⟩, ⟨n10, n79, Width.w16⟩, ⟨n10, n52, Width.w32⟩, ⟨n10, n80, Width.w32⟩, ⟨n10, n81, Width.w32⟩, ⟨n10, n83, Width.w32⟩]
def vecB : List SymStvBase := [⟨n59, Width.w32, 2⟩]
def vecG : List SymTerm := []
def tailW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n56, Width.w8, byteOf (selC c n156 n200)⟩, ⟨n10, n123, Width.w8, byteOf (selC c n204 n205)⟩, ⟨n10, n128, Width.w8, byteOf (selC c n209 n210)⟩, ⟨n10, n132, Width.w8, byteOf (selC c n214 n215)⟩, ⟨n10, n137, Width.w8, byteOf (selC c n219 n220)⟩, ⟨n10, n141, Width.w8, byteOf (selC c n224 n225)⟩, ⟨n10, n147, Width.w8, byteOf (selC c n229 n230)⟩, ⟨n10, n151, Width.w8, byteOf (selC c n234 n235)⟩]
def tailR : List SymGlobalRead := [⟨n10, n71, Width.w16⟩, ⟨n10, n52, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩, ⟨n10, n131, Width.w16⟩, ⟨n10, n80, Width.w16⟩, ⟨n10, n135, Width.w16⟩, ⟨n10, n136, Width.w16⟩, ⟨n10, n140, Width.w16⟩, ⟨n10, n81, Width.w16⟩, ⟨n10, n144, Width.w16⟩, ⟨n10, n146, Width.w16⟩, ⟨n10, n150, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n154, Width.w16⟩, ⟨n10, n155, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.Cmp16Nx.N
