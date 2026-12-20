import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the two-input elementwise kernel's symbolic run (bf16, vector width
8). Generated from the executor's output on the add kernel by `AddSym.lean`, with each stored value
written as the op's term function of the input cells: `ut` on two 16-bit elements, `vt` on two
32-bit pairs. Generated from the executor's
output by `AddSym.lean`; `AddSymPaths.lean` checks them against the executor in the Lean kernel. -/

namespace Sol.AddSym.N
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
def n44 : SymTerm := .var (Var.param 24 (Width.w32))
def n45 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n44
def n46 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n43 n45
def n47 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n46
def n48 : SymTerm := .var (Var.param 0 (Width.w64))
def n49 : SymTerm := .var (Var.param 40 (Width.w32))
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n49
def n51 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n50 n29
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n48 n51
def n53 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n41 n10
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n52 n53
def n55 : SymTerm := .const (14)
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n54 n55
def n57 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n56 n20
def n58 : SymTerm := .var (Var.param 8 (Width.w64))
def n59 : SymTerm := .var (Var.param 44 (Width.w32))
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n59
def n61 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n60 n29
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n58 n61
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n62 n53
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n63 n55
def n65 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n64 n20
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n53
def n67 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n55
def n68 : SymTerm := .const (18446744073709551600)
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n67 n68
def n70 : SymTerm := .const (4)
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n70
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n1
def n73 : SymTerm := .const (12)
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n73
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n70
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n1
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n73
def n78 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n70
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n1
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n73
def n81 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n82 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n81
def n83 : SymTerm := .const (18446744073709551615)
def n84 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n83
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n86 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n85 n45
def n87 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n84 n86
def n88 : SymTerm := .const (18446744073709551614)
def n89 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n88
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n90 n45
def n92 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n89 n91
def n93 : SymTerm := .const (18446744073709551613)
def n94 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n93
def n95 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n96 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n95 n45
def n97 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n94 n96
def n98 : SymTerm := .const (18446744073709551612)
def n99 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n98
def n100 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n70
def n101 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n100 n45
def n102 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n99 n101
def n103 : SymTerm := .const (18446744073709551611)
def n104 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n103
def n105 : SymTerm := .const (5)
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n105
def n107 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n106 n45
def n108 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n104 n107
def n109 : SymTerm := .const (18446744073709551610)
def n110 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n109
def n111 : SymTerm := .const (6)
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n111
def n113 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n112 n45
def n114 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n110 n113
def n115 : SymTerm := .const (18446744073709551609)
def n116 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n115
def n117 : SymTerm := .const (7)
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n117
def n119 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n118 n45
def n120 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n116 n119
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n29
def n122 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n29
def n123 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n29
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n70
def n125 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n111
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n111
def n127 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n111
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n1
def n129 : SymTerm := .const (10)
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n129
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n129
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n63 n129
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n66 n73
def n134 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n54
def n135 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n134
def n136 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n63
def n137 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n136
def n139 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n134
def n140 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n136
def n143 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n75
def n144 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n143
def n145 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n78
def n146 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n145
def n148 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n143
def n149 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n145
def n152 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n76
def n153 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n152
def n154 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n79
def n155 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n154
def n157 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n152
def n158 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n154
def n161 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n77
def n162 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n161
def n163 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n80
def n164 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n163
def n166 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n161
def n167 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n163
def n170 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n54
def n171 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n63
def n173 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n122
def n174 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n123
def n176 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n75
def n177 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n78
def n179 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n126
def n180 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n127
def n182 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n76
def n183 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n79
def n185 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n131
def n186 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n132
def n188 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n77
def n189 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n80
def vecR : List SymGlobalRead := [⟨n10, n54, Width.w32⟩, ⟨n10, n75, Width.w32⟩, ⟨n10, n76, Width.w32⟩, ⟨n10, n77, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n78, Width.w32⟩, ⟨n10, n79, Width.w32⟩, ⟨n10, n80, Width.w32⟩]
def vecB : List SymStvBase := [⟨n69, Width.w32, 4⟩]
def vecG : List SymTerm := []
def vecX : Bool := true
def tail0W : List SymGlobalWrite := []
def tail0R : List SymGlobalRead := []
def tail0B : List SymStvBase := []
def tail0G : List SymTerm := []
def tail0X : Bool := true
def tail1R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩]
def tail1B : List SymStvBase := []
def tail1G : List SymTerm := []
def tail1X : Bool := true
def tail2R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩]
def tail2B : List SymStvBase := []
def tail2G : List SymTerm := []
def tail2X : Bool := true
def tail3R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n78, Width.w16⟩]
def tail3B : List SymStvBase := []
def tail3G : List SymTerm := []
def tail3X : Bool := true
def tail4R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n78, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩]
def tail4B : List SymStvBase := []
def tail4G : List SymTerm := []
def tail4X : Bool := true
def tail5R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n78, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n79, Width.w16⟩]
def tail5B : List SymStvBase := []
def tail5G : List SymTerm := []
def tail5X : Bool := true
def tail6R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n78, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n79, Width.w16⟩, ⟨n10, n131, Width.w16⟩, ⟨n10, n132, Width.w16⟩]
def tail6B : List SymStvBase := []
def tail6G : List SymTerm := []
def tail6X : Bool := true
def tail7R : List SymGlobalRead := [⟨n10, n54, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n123, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n78, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n79, Width.w16⟩, ⟨n10, n131, Width.w16⟩, ⟨n10, n132, Width.w16⟩, ⟨n10, n77, Width.w16⟩, ⟨n10, n80, Width.w16⟩]
def tail7B : List SymStvBase := []
def tail7G : List SymTerm := []
def tail7X : Bool := true
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []
def exitX : Bool := true

def vecW (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n69, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n54) (.app1 (Fn1.initCell Width.w32) n63)⟩, ⟨n10, n71, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n75) (.app1 (Fn1.initCell Width.w32) n78)⟩, ⟨n10, n72, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n76) (.app1 (Fn1.initCell Width.w32) n79)⟩, ⟨n10, n74, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n77) (.app1 (Fn1.initCell Width.w32) n80)⟩]
def tail1W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩]
def tail2W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩]
def tail3W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩, ⟨n10, n124, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n78)⟩]
def tail4W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩, ⟨n10, n124, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n78)⟩, ⟨n10, n125, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n126) (.app1 (Fn1.initCell Width.w16) n127)⟩]
def tail5W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩, ⟨n10, n124, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n78)⟩, ⟨n10, n125, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n126) (.app1 (Fn1.initCell Width.w16) n127)⟩, ⟨n10, n128, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n76) (.app1 (Fn1.initCell Width.w16) n79)⟩]
def tail6W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩, ⟨n10, n124, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n78)⟩, ⟨n10, n125, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n126) (.app1 (Fn1.initCell Width.w16) n127)⟩, ⟨n10, n128, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n76) (.app1 (Fn1.initCell Width.w16) n79)⟩, ⟨n10, n130, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n131) (.app1 (Fn1.initCell Width.w16) n132)⟩]
def tail7W (ut vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n66, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n63)⟩, ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n122) (.app1 (Fn1.initCell Width.w16) n123)⟩, ⟨n10, n124, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n78)⟩, ⟨n10, n125, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n126) (.app1 (Fn1.initCell Width.w16) n127)⟩, ⟨n10, n128, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n76) (.app1 (Fn1.initCell Width.w16) n79)⟩, ⟨n10, n130, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n131) (.app1 (Fn1.initCell Width.w16) n132)⟩, ⟨n10, n133, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n77) (.app1 (Fn1.initCell Width.w16) n80)⟩]

end Sol.AddSym.N
