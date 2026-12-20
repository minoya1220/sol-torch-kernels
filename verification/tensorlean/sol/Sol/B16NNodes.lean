import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the 16-bit two-input elementwise kernel whose first input has an
arbitrary row stride and whose second input is contiguous along the row (`row_steps = (None, 1)`). This
kernel is the `B16M` kernel (first input contiguous, second strided) with the two inputs' roles
exchanged: the contiguous input is read through parameters 8 and 44 and the strided one through 0, 40
and 52. The terms below are `B16MNodes`' terms with parameters 0 and 8, and 40 and 44, exchanged, and
keep its numbering; `B16NPaths.lean` checks them against TensorLean's executor on the bf16 add kernel.
In `vecW vt` and `tail7W bt` the first argument is the contiguous input's cell or element. The reads
come in the kernel's order: the strided input's before the contiguous input's. -/

namespace Sol.B16N.N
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
def n48 : SymTerm := .var (Var.param 8 (Width.w64))
def n49 : SymTerm := .var (Var.param 44 (Width.w32))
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
def n70 : SymTerm := .var (Var.param 0 (Width.w64))
def n71 : SymTerm := .var (Var.param 40 (Width.w32))
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n71
def n73 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n72 n29
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n70 n73
def n75 : SymTerm := .var (Var.param 52 (Width.w32))
def n76 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n75
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n41 n76
def n78 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n77 n10
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n78
def n80 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n75 n29
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n79 n80
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n81 n80
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n82 n80
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n83 n80
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n84 n80
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n85 n80
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n86 n80
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n89 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n88
def n90 : SymTerm := .const (18446744073709551615)
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n90
def n92 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n92 n45
def n94 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n91 n93
def n95 : SymTerm := .const (18446744073709551614)
def n96 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n95
def n97 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n98 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n97 n45
def n99 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n96 n98
def n100 : SymTerm := .const (18446744073709551613)
def n101 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n100
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n102 n45
def n104 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n101 n103
def n105 : SymTerm := .const (18446744073709551612)
def n106 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n105
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n62
def n108 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n107 n45
def n109 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n106 n108
def n110 : SymTerm := .const (18446744073709551611)
def n111 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n110
def n112 : SymTerm := .const (5)
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n112
def n114 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n113 n45
def n115 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n111 n114
def n116 : SymTerm := .const (18446744073709551610)
def n117 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n116
def n118 : SymTerm := .const (6)
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n118
def n120 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n119 n45
def n121 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n117 n120
def n122 : SymTerm := .const (18446744073709551609)
def n123 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n122
def n124 : SymTerm := .const (7)
def n125 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n124
def n126 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n125 n45
def n127 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n123 n126
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n29
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n29
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n92 n76
def n131 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n130 n10
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n131
def n133 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n62
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n97 n76
def n135 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n134 n10
def n136 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n135
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n118
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n118
def n139 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n102 n76
def n140 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n139 n10
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n140
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n1
def n143 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n107 n76
def n144 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n143 n10
def n145 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n144
def n146 : SymTerm := .const (10)
def n147 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n146
def n148 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n146
def n149 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n113 n76
def n150 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n149 n10
def n151 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n150
def n152 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n65
def n153 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n119 n76
def n154 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n153 n10
def n155 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n154
def n156 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n58 n55
def n157 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n54 n55
def n158 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n125 n76
def n159 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n158 n10
def n160 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n74 n159

def vecW (vt : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n61, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n54) (.app1 (Fn1.initCell Width.w16) n79) (.app1 (Fn1.initCell Width.w16) n81)⟩, ⟨n10, n63, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n67) (.app1 (Fn1.initCell Width.w16) n82) (.app1 (Fn1.initCell Width.w16) n83)⟩, ⟨n10, n64, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n68) (.app1 (Fn1.initCell Width.w16) n84) (.app1 (Fn1.initCell Width.w16) n85)⟩, ⟨n10, n66, Width.w32, vt (.app1 (Fn1.initCell Width.w32) n69) (.app1 (Fn1.initCell Width.w16) n86) (.app1 (Fn1.initCell Width.w16) n87)⟩]
def vecR : List SymGlobalRead := [⟨n10, n79, Width.w16⟩, ⟨n10, n81, Width.w16⟩, ⟨n10, n82, Width.w16⟩, ⟨n10, n83, Width.w16⟩, ⟨n10, n84, Width.w16⟩, ⟨n10, n85, Width.w16⟩, ⟨n10, n86, Width.w16⟩, ⟨n10, n87, Width.w16⟩, ⟨n10, n54, Width.w32⟩, ⟨n10, n67, Width.w32⟩, ⟨n10, n68, Width.w32⟩, ⟨n10, n69, Width.w32⟩]
def vecB : List SymStvBase := [⟨n61, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tail7W (bt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n58, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n54) (.app1 (Fn1.initCell Width.w16) n79)⟩, ⟨n10, n128, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n129) (.app1 (Fn1.initCell Width.w16) n132)⟩, ⟨n10, n133, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n67) (.app1 (Fn1.initCell Width.w16) n136)⟩, ⟨n10, n137, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n138) (.app1 (Fn1.initCell Width.w16) n141)⟩, ⟨n10, n142, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n68) (.app1 (Fn1.initCell Width.w16) n145)⟩, ⟨n10, n147, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n148) (.app1 (Fn1.initCell Width.w16) n151)⟩, ⟨n10, n152, Width.w16, bt (.app1 (Fn1.initCell Width.w16) n69) (.app1 (Fn1.initCell Width.w16) n155)⟩]
def tail7R : List SymGlobalRead := [⟨n10, n79, Width.w16⟩, ⟨n10, n54, Width.w16⟩, ⟨n10, n132, Width.w16⟩, ⟨n10, n129, Width.w16⟩, ⟨n10, n136, Width.w16⟩, ⟨n10, n67, Width.w16⟩, ⟨n10, n141, Width.w16⟩, ⟨n10, n138, Width.w16⟩, ⟨n10, n145, Width.w16⟩, ⟨n10, n68, Width.w16⟩, ⟨n10, n151, Width.w16⟩, ⟨n10, n148, Width.w16⟩, ⟨n10, n155, Width.w16⟩, ⟨n10, n69, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.B16N.N
