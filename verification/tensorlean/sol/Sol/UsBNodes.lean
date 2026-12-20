import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the 16-bit (bf16 or fp16) one-input elementwise kernel whose input
has an arbitrary row stride (element step `ss`, `row_steps = (None,)`), read off TensorLean's executor
on the bf16 neg kernel. The stored values are parameters: `ut` of one input element in the tail, and in the vector
path two results packed into each 32-bit store. `UsBPaths.lean` checks the records against the
executor. -/

namespace Sol.UsB.N
def n0 : SymTerm := .var (Var.sreg (SReg.ctaidX))
def n1 : SymTerm := .const (8)
def n2 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) n0 n1
def n3 : SymTerm := .var (Var.tid)
def n4 : SymTerm := .app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) n2 n3
def n5 : SymTerm := .var (Var.param 24 (Width.w32))
def n6 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) n4 n5
def n7 : SymTerm := .var (Var.param 20 (Width.w32))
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
def n18 : SymTerm := .var (Var.param 8 (Width.w64))
def n19 : SymTerm := .app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) n11 n4
def n20 : SymTerm := .const (0)
def n21 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) n19 n20
def n22 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w32 }) n4 n13
def n23 : SymTerm := .app2 (Fn2.pbin (PBin.and)) n21 n22
def n24 : SymTerm := .const (4294967295)
def n25 : SymTerm := .app3 (Fn3.selp) n23 n24 n20
def n26 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) n12 n25
def n27 : SymTerm := .var (Var.param 36 (Width.w32))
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
def n44 : SymTerm := .var (Var.param 16 (Width.w32))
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
def n60 : SymTerm := .var (Var.param 32 (Width.w32))
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n60
def n62 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n61 n29
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n59 n62
def n64 : SymTerm := .var (Var.param 40 (Width.w32))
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
def n77 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n41 n45
def n78 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n42 n77
def n79 : SymTerm := .const (18446744073709551615)
def n80 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n79
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n10
def n82 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n81 n45
def n83 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n80 n82
def n84 : SymTerm := .const (18446744073709551614)
def n85 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n84
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n29
def n87 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n86 n45
def n88 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n85 n87
def n89 : SymTerm := .const (18446744073709551613)
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n89
def n91 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n15
def n92 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n91 n45
def n93 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n90 n92
def n94 : SymTerm := .const (18446744073709551612)
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n94
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n54
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n96 n45
def n98 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n95 n97
def n99 : SymTerm := .const (18446744073709551611)
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n99
def n101 : SymTerm := .const (5)
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n101
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n102 n45
def n104 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n100 n103
def n105 : SymTerm := .const (18446744073709551610)
def n106 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n105
def n107 : SymTerm := .const (6)
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n107
def n109 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n108 n45
def n110 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n106 n109
def n111 : SymTerm := .const (18446744073709551609)
def n112 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n41 n111
def n113 : SymTerm := .const (7)
def n114 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n41 n113
def n115 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n114 n45
def n116 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n112 n115
def n117 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n29
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n81 n65
def n119 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n118 n10
def n120 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n119
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n54
def n122 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n86 n65
def n123 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n122 n10
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n123
def n125 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n107
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n91 n65
def n127 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n126 n10
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n127
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n1
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n96 n65
def n131 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n130 n10
def n132 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n131
def n133 : SymTerm := .const (10)
def n134 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n133
def n135 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n102 n65
def n136 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n135 n10
def n137 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n136
def n138 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n57
def n139 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n108 n65
def n140 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n139 n10
def n141 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n140
def n142 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n49 n50
def n143 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n114 n65
def n144 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n143 n10
def n145 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n63 n144

def vecW (pt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n53, Width.w32, pt (.app1 (Fn1.initCell Width.w16) n68) (.app1 (Fn1.initCell Width.w16) n70)⟩, ⟨n10, n55, Width.w32, pt (.app1 (Fn1.initCell Width.w16) n71) (.app1 (Fn1.initCell Width.w16) n72)⟩,
   ⟨n10, n56, Width.w32, pt (.app1 (Fn1.initCell Width.w16) n73) (.app1 (Fn1.initCell Width.w16) n74)⟩, ⟨n10, n58, Width.w32, pt (.app1 (Fn1.initCell Width.w16) n75) (.app1 (Fn1.initCell Width.w16) n76)⟩]
def vecR : List SymGlobalRead := [⟨n10, n68, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n72, Width.w16⟩,
  ⟨n10, n73, Width.w16⟩, ⟨n10, n74, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n76, Width.w16⟩]
def vecB : List SymStvBase := [⟨n53, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tail7W (ut : SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n49, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n68)⟩, ⟨n10, n117, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n120)⟩,
   ⟨n10, n121, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n124)⟩, ⟨n10, n125, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n128)⟩,
   ⟨n10, n129, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n132)⟩, ⟨n10, n134, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n137)⟩,
   ⟨n10, n138, Width.w16, ut (.app1 (Fn1.initCell Width.w16) n141)⟩]
def tail7R : List SymGlobalRead := [⟨n10, n68, Width.w16⟩, ⟨n10, n120, Width.w16⟩, ⟨n10, n124, Width.w16⟩,
  ⟨n10, n128, Width.w16⟩, ⟨n10, n132, Width.w16⟩, ⟨n10, n137, Width.w16⟩, ⟨n10, n141, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.UsB.N
