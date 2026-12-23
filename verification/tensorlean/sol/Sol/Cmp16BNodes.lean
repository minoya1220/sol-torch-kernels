import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the bf16 and fp16 comparison kernels' symbolic run (vector width 8,
bool output). Generated from the executor's output on the bf16 eq kernel by `Cmp16BSymX.lean`, with each
stored value written through the comparison `c` of two 16-bit input elements: in the vector path the
elements are the halves of 32-bit input loads and the eight 0-or-1 results are packed into two 32-bit
words (`prmt`, as in `Sol.CmpNodes`) stored by one vector store; in the tail path each result is
stored as one byte. `Cmp16BPaths.lean` checks the records against the executor in the Lean kernel. -/

namespace Sol.Cmp16B.N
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
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n29 n38
def n57 : SymTerm := .const (7)
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n57
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n58 n35
def n60 : SymTerm := .const (4)
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n60
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n60
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n64 : SymTerm := .const (12)
def n65 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n64
def n66 : SymTerm := .var (Var.param 8 (Width.w64))
def n67 : SymTerm := .var (Var.param 44 (Width.w32))
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n67
def n69 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n68 n48
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n69
def n71 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n38 n42
def n72 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n39 n71
def n73 : SymTerm := .const (18446744073709551615)
def n74 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n73
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n10
def n76 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n75 n42
def n77 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n74 n76
def n78 : SymTerm := .const (18446744073709551614)
def n79 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n78
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n48
def n81 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n80 n42
def n82 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n79 n81
def n83 : SymTerm := .const (18446744073709551613)
def n84 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n83
def n85 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n15
def n86 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n85 n42
def n87 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n84 n86
def n88 : SymTerm := .const (18446744073709551612)
def n89 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n88
def n90 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n60
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n90 n42
def n92 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n89 n91
def n93 : SymTerm := .const (18446744073709551611)
def n94 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n93
def n95 : SymTerm := .const (5)
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n95
def n97 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n96 n42
def n98 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n94 n97
def n99 : SymTerm := .const (18446744073709551610)
def n100 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n99
def n101 : SymTerm := .const (6)
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n101
def n103 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n102 n42
def n104 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n100 n103
def n105 : SymTerm := .const (18446744073709551609)
def n106 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n38 n105
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n38 n57
def n108 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n107 n42
def n109 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n106 n108
def n110 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n10
def n111 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n48
def n112 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n48
def n113 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n15
def n114 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n101
def n115 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n60
def n116 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n95
def n117 : SymTerm := .const (10)
def n118 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n117
def n119 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n101
def n120 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n57
def n121 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n122 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n52
def n123 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n122
def n124 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n70
def n127 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n122
def n130 : SymTerm := .const (13120)
def n132 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n62
def n133 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n132
def n136 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n132
def n140 : SymTerm := .const (21520)
def n142 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n63
def n143 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n142
def n146 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n142
def n150 : SymTerm := .app1 (Fn1.initCell (Width.w32)) n65
def n151 : SymTerm := .app1 (Fn1.lo (PackTy.b32)) n150
def n154 : SymTerm := .app1 (Fn1.hi (PackTy.b32)) n150
def n159 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n52
def n163 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n111
def n167 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n62
def n171 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n114
def n175 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n63
def n179 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n118
def n183 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n65
def n187 : SymTerm := .app1 (Fn1.initCell (Width.w16)) n121

def selC (c : Fn2) (x y : SymTerm) : SymTerm := .app3 .selp (.app2 c x y) n10 n20
/-- Four results packed into one word: bytes 0 to 3 (`prmt` with selectors 0x3340, then 0x5410). -/
def pack4 (s0 s1 s2 s3 : SymTerm) : SymTerm :=
  .app3 .prmt (.app3 .prmt s0 s1 n130) (.app3 .prmt s2 s3 n130) n140
/-- One result as the byte the tail path stores. -/
def byteOf (s : SymTerm) : SymTerm :=
  .app1 (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (CTy.int false Width.w8) (CTy.int false Width.w16) Width.w8 Width.w16) s

def vecW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n59, Width.w32, pack4 (selC c n123 n124) (selC c n127 n124) (selC c n133 n124) (selC c n136 n124)⟩,
   ⟨n10, n61, Width.w32, pack4 (selC c n143 n124) (selC c n146 n124) (selC c n151 n124) (selC c n154 n124)⟩]
def vecR : List SymGlobalRead := [⟨n10, n52, Width.w32⟩, ⟨n10, n62, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n65, Width.w32⟩, ⟨n10, n70, Width.w16⟩]
def vecB : List SymStvBase := [⟨n59, Width.w32, 2⟩]
def vecG : List SymTerm := []
def tailW (c : Fn2) : List SymGlobalWrite :=
  [⟨n10, n56, Width.w8, byteOf (selC c n159 n124)⟩, ⟨n10, n110, Width.w8, byteOf (selC c n163 n124)⟩,
   ⟨n10, n112, Width.w8, byteOf (selC c n167 n124)⟩, ⟨n10, n113, Width.w8, byteOf (selC c n171 n124)⟩,
   ⟨n10, n115, Width.w8, byteOf (selC c n175 n124)⟩, ⟨n10, n116, Width.w8, byteOf (selC c n179 n124)⟩,
   ⟨n10, n119, Width.w8, byteOf (selC c n183 n124)⟩, ⟨n10, n120, Width.w8, byteOf (selC c n187 n124)⟩]
def tailR : List SymGlobalRead := [⟨n10, n52, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n111, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n62, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n114, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n63, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n118, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n65, Width.w16⟩, ⟨n10, n70, Width.w16⟩, ⟨n10, n121, Width.w16⟩, ⟨n10, n70, Width.w16⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.Cmp16B.N
