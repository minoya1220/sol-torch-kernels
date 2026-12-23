import Sol.NzDiv
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the three-input elementwise kernel's symbolic run (fp32, vector
width 4). Generated from the executor's output on the fp32 addcmul kernel by `F32TSymX.lean`, with
each stored value written as the op's term function `ut` of the three input elements: in the vector
path the elements are the low and high 32-bit halves of the 64-bit input loads, in the tail path
they are 32-bit loads. `F32TPaths.lean` checks the records against the executor. -/

namespace Sol.F32T.N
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
def n15 : SymTerm := .const (2)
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
def n42 : SymTerm := .var (Var.param 32 (Width.w32))
def n43 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n42
def n44 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n41 n43
def n45 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n44
def n46 : SymTerm := .var (Var.param 0 (Width.w64))
def n47 : SymTerm := .var (Var.param 48 (Width.w32))
def n48 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n47
def n49 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n48 n29
def n50 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n46 n49
def n51 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n39 n15
def n52 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n50 n51
def n53 : SymTerm := .const (12)
def n54 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n52 n53
def n55 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n54 n20
def n56 : SymTerm := .var (Var.param 8 (Width.w64))
def n57 : SymTerm := .var (Var.param 52 (Width.w32))
def n58 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n57
def n59 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n58 n29
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n56 n59
def n61 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n60 n51
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n61 n53
def n63 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n62 n20
def n64 : SymTerm := .var (Var.param 16 (Width.w64))
def n65 : SymTerm := .var (Var.param 56 (Width.w32))
def n66 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n26 n65
def n67 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n66 n29
def n68 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n64 n67
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n68 n51
def n70 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n69 n53
def n71 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n70 n20
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n31 n51
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n72 n53
def n74 : SymTerm := .const (18446744073709551600)
def n75 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n73 n74
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n29
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n1
def n78 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n75 n53
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n1
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n1
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n1
def n82 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n39 n43
def n83 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n40 n82
def n84 : SymTerm := .const (18446744073709551615)
def n85 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n84
def n86 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n10
def n87 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n86 n43
def n88 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n85 n87
def n89 : SymTerm := .const (18446744073709551614)
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n89
def n91 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n15
def n92 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n91 n43
def n93 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n90 n92
def n94 : SymTerm := .const (18446744073709551613)
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n39 n94
def n96 : SymTerm := .const (3)
def n97 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n96
def n98 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n97 n43
def n99 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n95 n98
def n100 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n29
def n101 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n29
def n102 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n29
def n103 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n29
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n1
def n105 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n72 n53
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n52 n53
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n61 n53
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n69 n53

def vecW (ut : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n75, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n61)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n69))⟩, ⟨n10, n76, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n52)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n61)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n69))⟩, ⟨n10, n77, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n79)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n80)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n81))⟩, ⟨n10, n78, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n79)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n80)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n81))⟩]
def vecR : List SymGlobalRead := [⟨n10, n52, Width.w64⟩, ⟨n10, n79, Width.w64⟩, ⟨n10, n61, Width.w64⟩, ⟨n10, n80, Width.w64⟩, ⟨n10, n69, Width.w64⟩, ⟨n10, n81, Width.w64⟩]
def vecB : List SymStvBase := [⟨n75, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW (ut : SymTerm → SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n72, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n52) (.app1 (Fn1.initCell Width.w32) n61) (.app1 (Fn1.initCell Width.w32) n69)⟩, ⟨n10, n100, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n101) (.app1 (Fn1.initCell Width.w32) n102) (.app1 (Fn1.initCell Width.w32) n103)⟩, ⟨n10, n104, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n79) (.app1 (Fn1.initCell Width.w32) n80) (.app1 (Fn1.initCell Width.w32) n81)⟩, ⟨n10, n105, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n106) (.app1 (Fn1.initCell Width.w32) n107) (.app1 (Fn1.initCell Width.w32) n108)⟩]
def tailR : List SymGlobalRead := [⟨n10, n52, Width.w32⟩, ⟨n10, n61, Width.w32⟩, ⟨n10, n69, Width.w32⟩, ⟨n10, n101, Width.w32⟩, ⟨n10, n102, Width.w32⟩, ⟨n10, n103, Width.w32⟩, ⟨n10, n79, Width.w32⟩, ⟨n10, n80, Width.w32⟩, ⟨n10, n81, Width.w32⟩, ⟨n10, n106, Width.w32⟩, ⟨n10, n107, Width.w32⟩, ⟨n10, n108, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32T.N
