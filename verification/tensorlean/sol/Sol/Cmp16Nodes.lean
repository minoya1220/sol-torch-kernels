import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 comparison kernels' symbolic run (vector width 8,
bool output). Generated from the executor's output on the bf16 eq kernel by `Cmp16SymX.lean`, with each
stored value written through the comparison `c` of two 16-bit input elements: in the vector path the
elements are the halves of 32-bit input loads and the eight 0-or-1 results are packed into two 32-bit
words (`prmt`, as in `Sol.CmpNodes`) stored by one vector store; in the tail path each result is
stored as one byte. `Cmp16Paths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.Cmp16.N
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
def n45 : SymTerm := .var (Var.param 0 (Width.w64))
def n46 : SymTerm := .var (Var.param 40 (Width.w32))
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n46
def n48 : SymTerm := .const (2)
def n49 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n47 n48
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n45 n49
def n51 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n38 n10
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n51
def n53 : SymTerm := .const (14)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .var (Var.param 8 (Width.w64))
def n57 : SymTerm := .var (Var.param 44 (Width.w32))
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n57
def n59 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n58 n48
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n59
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n60 n51
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n61 n53
def n63 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n62 n20
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n38
def n65 : SymTerm := .const (7)
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n65
def n67 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n66 n35
def n68 : SymTerm := .const (4)
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n67 n68
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n68
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n72 : SymTerm := .const (12)
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n72
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n68
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n1
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n72
def n77 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n38 n42
def n78 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n77
def n79 : SymTerm := .const (18446744073709551615)
def n80 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n79
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n10
def n82 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n81 n42
def n83 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n80 n82
def n84 : SymTerm := .const (18446744073709551614)
def n85 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n84
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n48
def n87 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n86 n42
def n88 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n85 n87
def n89 : SymTerm := .const (18446744073709551613)
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n89
def n91 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n15
def n92 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n91 n42
def n93 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n90 n92
def n94 : SymTerm := .const (18446744073709551612)
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n94
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n68
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n96 n42
def n98 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n95 n97
def n99 : SymTerm := .const (18446744073709551611)
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n99
def n101 : SymTerm := .const (5)
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n101
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n102 n42
def n104 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n100 n103
def n105 : SymTerm := .const (18446744073709551610)
def n106 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n105
def n107 : SymTerm := .const (6)
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n107
def n109 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n108 n42
def n110 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n106 n109
def n111 : SymTerm := .const (18446744073709551609)
def n112 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n111
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n65
def n114 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n113 n42
def n115 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n112 n114
def n116 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n10
def n117 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n48
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n48
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n48
def n120 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n15
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n107
def n122 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n107
def n123 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n68
def n124 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n101
def n125 : SymTerm := .const (10)
def n126 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n125
def n127 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n125
def n128 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n107
def n129 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n64 n65
def n130 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n131 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n53
def n132 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n52
def n133 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n132
def n134 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n61
def n135 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n134
def n138 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n132
def n139 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n134
def n142 : SymTerm := .const (13120)
def n144 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n70
def n145 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n144
def n146 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n74
def n147 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n146
def n150 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n144
def n151 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n146
def n155 : SymTerm := .const (21520)
def n157 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n71
def n158 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n157
def n159 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n75
def n160 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n159
def n163 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n157
def n164 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n159
def n168 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n73
def n169 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n168
def n170 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n76
def n171 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n170
def n174 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n168
def n175 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n170
def n180 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n52
def n181 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n61
def n185 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n117
def n186 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n118
def n190 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n70
def n191 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n74
def n195 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n121
def n196 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n122
def n200 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n71
def n201 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n75
def n205 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n126
def n206 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n127
def n210 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n73
def n211 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n76
def n215 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n130
def n216 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n131

/-- The comparison `c` of `x` and `y` as 0 or 1 (`selp`). -/
def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) n10 n20
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 n142) (.app3 .prmt s2 s3 n142) n155
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

def vecW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n67, Width.w32, pack4 (selC c n133 n135) (selC c n138 n139) (selC c n145 n147) (selC c n150 n151)⟩,
   ⟨n10, n69, Width.w32, pack4 (selC c n158 n160) (selC c n163 n164) (selC c n169 n171) (selC c n174 n175)⟩]
def vecR : List SymGlobalRead := [⟨n10, n52, Width.w32⟩, ⟨n10, n70, Width.w32⟩, ⟨n10, n71, Width.w32⟩, ⟨n10, n73, Width.w32⟩, ⟨n10, n61, Width.w32⟩, ⟨n10, n74, Width.w32⟩, ⟨n10, n75, Width.w32⟩, ⟨n10, n76, Width.w32⟩]
def vecB : List SymStvBase := [⟨n67, Width.w32, 2⟩]
def vecG : List SymTerm := []
def tailW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n64, Width.w8, byteOf (selC c n180 n181)⟩, ⟨n10, n116, Width.w8, byteOf (selC c n185 n186)⟩,
   ⟨n10, n119, Width.w8, byteOf (selC c n190 n191)⟩, ⟨n10, n120, Width.w8, byteOf (selC c n195 n196)⟩,
   ⟨n10, n123, Width.w8, byteOf (selC c n200 n201)⟩, ⟨n10, n124, Width.w8, byteOf (selC c n205 n206)⟩,
   ⟨n10, n128, Width.w8, byteOf (selC c n210 n211)⟩, ⟨n10, n129, Width.w8, byteOf (selC c n215 n216)⟩]
def tailR : List SymGlobalRead := [⟨n10, n52, Width.w16⟩, ⟨n10, n61, Width.w16⟩, ⟨n10, n117, Width.w16⟩, ⟨n10, n118, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n74, Width.w16⟩, ⟨n10, n121, Width.w16⟩, ⟨n10, n122, Width.w16⟩, ⟨n10, n71, Width.w16⟩, ⟨n10, n75, Width.w16⟩, ⟨n10, n126, Width.w16⟩, ⟨n10, n127, Width.w16⟩, ⟨n10, n73, Width.w16⟩, ⟨n10, n76, Width.w16⟩, ⟨n10, n130, Width.w16⟩, ⟨n10, n131, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.Cmp16.N
