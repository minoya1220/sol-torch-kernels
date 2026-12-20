import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 two-input elementwise kernel whose first input has an
arbitrary row stride and whose second input is contiguous along the row (`row_steps = (None, 1)`). This
kernel is the `F32M` kernel (first input contiguous, second strided) with the two inputs' roles
exchanged: the contiguous input is read through parameters 8 and 44 and the strided one through 0, 40
and 52. The terms below are `F32MNodes`' terms with parameters 0 and 8, and 40 and 44, exchanged, and
keep its numbering; `F32NPaths.lean` checks them against TensorLean's executor on the fp32 add kernel.
In `vecW vt` and `tailW bt` the first argument is the contiguous input's element. The reads come in the
kernel's order: the strided input's before the contiguous input's. -/

namespace Sol.F32N.N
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
def n15 : SymTerm := .const (2)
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
def n42 : SymTerm := .var (Var.param 24 (Width.w32))
def n43 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n42
def n44 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n41 n43
def n45 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n44
def n46 : SymTerm := .var (Var.param 8 (Width.w64))
def n47 : SymTerm := .var (Var.param 44 (Width.w32))
def n48 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n47
def n49 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n48 n29
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n49
def n51 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n39 n15
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n51
def n53 : SymTerm := .const (12)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n51
def n57 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n53
def n58 : SymTerm := .const (18446744073709551600)
def n59 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n57 n58
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n29
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n1
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n59 n53
def n63 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n64 : SymTerm := .var (Var.param 0 (Width.w64))
def n65 : SymTerm := .var (Var.param 40 (Width.w32))
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n65
def n67 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n66 n29
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n67
def n69 : SymTerm := .var (Var.param 52 (Width.w32))
def n70 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n69
def n71 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n39 n70
def n72 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n71 n15
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n72
def n74 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n69 n29
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n73 n74
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n75 n74
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n76 n74
def n78 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n39 n43
def n79 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n78
def n80 : SymTerm := .const (18446744073709551615)
def n81 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n80
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n10
def n83 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n82 n43
def n84 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n81 n83
def n85 : SymTerm := .const (18446744073709551614)
def n86 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n85
def n87 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n15
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n87 n43
def n89 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n86 n88
def n90 : SymTerm := .const (18446744073709551613)
def n91 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n90
def n92 : SymTerm := .const (3)
def n93 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n92
def n94 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n93 n43
def n95 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n91 n94
def n96 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n29
def n97 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n29
def n98 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n82 n70
def n99 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n98 n15
def n100 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n99
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n1
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n87 n70
def n103 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n102 n15
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n103
def n105 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n56 n53
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) n93 n70
def n108 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n107 n15
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n108

def vecW (vt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n59, Width.w32, vt (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52)) (.app1 (Fn1.initCell Width.w32) n73)⟩, ⟨n10, n60, Width.w32, vt (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52)) (.app1 (Fn1.initCell Width.w32) n75)⟩, ⟨n10, n61, Width.w32, vt (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n63)) (.app1 (Fn1.initCell Width.w32) n76)⟩, ⟨n10, n62, Width.w32, vt (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n63)) (.app1 (Fn1.initCell Width.w32) n77)⟩]
def vecR : List SymGlobalRead := [⟨n10, n73, Width.w32⟩, ⟨n10, n75, Width.w32⟩, ⟨n10, n76, Width.w32⟩, ⟨n10, n77, Width.w32⟩, ⟨n10, n52, Width.w64⟩, ⟨n10, n63, Width.w64⟩]
def vecB : List SymStvBase := [⟨n59, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW (bt : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite :=
  [⟨n10, n56, Width.w32, bt (.app1 (Fn1.initCell Width.w32) n52) (.app1 (Fn1.initCell Width.w32) n73)⟩, ⟨n10, n96, Width.w32, bt (.app1 (Fn1.initCell Width.w32) n97) (.app1 (Fn1.initCell Width.w32) n100)⟩, ⟨n10, n101, Width.w32, bt (.app1 (Fn1.initCell Width.w32) n63) (.app1 (Fn1.initCell Width.w32) n104)⟩, ⟨n10, n105, Width.w32, bt (.app1 (Fn1.initCell Width.w32) n106) (.app1 (Fn1.initCell Width.w32) n109)⟩]
def tailR : List SymGlobalRead := [⟨n10, n73, Width.w32⟩, ⟨n10, n52, Width.w32⟩, ⟨n10, n100, Width.w32⟩, ⟨n10, n97, Width.w32⟩, ⟨n10, n104, Width.w32⟩, ⟨n10, n63, Width.w32⟩, ⟨n10, n109, Width.w32⟩, ⟨n10, n106, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32N.N
