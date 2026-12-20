import Sol.NzDiv2
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.StmtCert

/-! Terms and per-path records of the fp32 two-input elementwise kernel with both inputs and the output
contiguous along the row and two outer dimensions (`n_outer = 2`), read off TensorLean's executor on the
fp32 add kernel by `F32OSymX.lean`. Each row's base address is `ptr + 4 ((q mod S0) s0 + (q / S0) s1)`
for row `q`, the first outer size `S0` and the tensor's two outer strides. The stored value is a
parameter `ut` of the two input elements. `F32OPaths.lean` checks the records against the executor. -/

namespace Sol.F32O.N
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
def n27 : SymTerm := .var (Var.param 36 (Width.w32))
def n28 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) n27 n8
def n29 : SymTerm := .app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) n28 n10
def n30 : SymTerm := .app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) n26 n29
def n31 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n30 n29
def n32 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) n26 n31
def n33 : SymTerm := .var (Var.param 60 (Width.w32))
def n34 : SymTerm := .var (Var.param 64 (Width.w32))
def n35 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n30 n34
def n36 : SymTerm := .app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) n32 n33 n35
def n37 : SymTerm := .const (4)
def n38 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n36 n37
def n39 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n18 n38
def n40 : SymTerm := .app2 (Fn2.shr { basic := Basic.s, width := Width.w64 }) n39 n15
def n41 : SymTerm := .const (62)
def n42 : SymTerm := .app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) n40 n41
def n43 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n40 n42
def n44 : SymTerm := .const (18446744073709551612)
def n45 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n43 n44
def n46 : SymTerm := .app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) n45 n40
def n47 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n17 n46
def n48 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n47 n20
def n49 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n47 n37
def n50 : SymTerm := .var (Var.param 24 (Width.w32))
def n51 : SymTerm := .app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) n50
def n52 : SymTerm := .app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w64 }) n49 n51
def n53 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n48 n52
def n54 : SymTerm := .var (Var.param 0 (Width.w64))
def n55 : SymTerm := .var (Var.param 44 (Width.w32))
def n56 : SymTerm := .var (Var.param 48 (Width.w32))
def n57 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n30 n56
def n58 : SymTerm := .app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) n32 n55 n57
def n59 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n58 n37
def n60 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n54 n59
def n61 : SymTerm := .app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) n47 n15
def n62 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n60 n61
def n63 : SymTerm := .const (12)
def n64 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n62 n63
def n65 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n64 n20
def n66 : SymTerm := .var (Var.param 8 (Width.w64))
def n67 : SymTerm := .var (Var.param 52 (Width.w32))
def n68 : SymTerm := .var (Var.param 56 (Width.w32))
def n69 : SymTerm := .app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) n30 n68
def n70 : SymTerm := .app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) n32 n67 n69
def n71 : SymTerm := .app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) n70 n37
def n72 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n66 n71
def n73 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n72 n61
def n74 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n73 n63
def n75 : SymTerm := .app2 (Fn2.setp (Cmp.ne) { basic := Basic.b, width := Width.w64 }) n74 n20
def n76 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n39 n61
def n77 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n76 n63
def n78 : SymTerm := .const (18446744073709551600)
def n79 : SymTerm := .app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) n77 n78
def n80 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n79 n37
def n81 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n79 n1
def n82 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n79 n63
def n83 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n1
def n84 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n73 n1
def n85 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n47 n51
def n86 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n48 n85
def n87 : SymTerm := .const (18446744073709551615)
def n88 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n47 n87
def n89 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n47 n10
def n90 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n89 n51
def n91 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n88 n90
def n92 : SymTerm := .const (18446744073709551614)
def n93 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n47 n92
def n94 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n47 n15
def n95 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n94 n51
def n96 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n93 n95
def n97 : SymTerm := .const (18446744073709551613)
def n98 : SymTerm := .app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) n47 n97
def n99 : SymTerm := .const (3)
def n100 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) n47 n99
def n101 : SymTerm := .app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) n100 n51
def n102 : SymTerm := .app2 (Fn2.pbin (PBin.or)) n98 n101
def n103 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n76 n37
def n104 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n37
def n105 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n73 n37
def n106 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n76 n1
def n107 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n76 n63
def n108 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n62 n63
def n109 : SymTerm := .app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) n73 n63

def vecW (ut : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n79, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n62)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n73))⟩, ⟨n10, n80, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n62)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n73))⟩, ⟨n10, n81, Width.w32, ut (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n83)) (.app1 (Fn1.lo PackTy.b64) (.app1 (Fn1.initCell Width.w64) n84))⟩, ⟨n10, n82, Width.w32, ut (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n83)) (.app1 (Fn1.hi PackTy.b64) (.app1 (Fn1.initCell Width.w64) n84))⟩]
def vecR : List SymGlobalRead := [⟨n10, n62, Width.w64⟩, ⟨n10, n83, Width.w64⟩, ⟨n10, n73, Width.w64⟩, ⟨n10, n84, Width.w64⟩]
def vecB : List SymStvBase := [⟨n79, Width.w32, 4⟩]
def vecG : List SymTerm := []
def tailW (ut : SymTerm → SymTerm → SymTerm) : List SymGlobalWrite := [⟨n10, n76, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n62) (.app1 (Fn1.initCell Width.w32) n73)⟩, ⟨n10, n103, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n104) (.app1 (Fn1.initCell Width.w32) n105)⟩, ⟨n10, n106, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n83) (.app1 (Fn1.initCell Width.w32) n84)⟩, ⟨n10, n107, Width.w32, ut (.app1 (Fn1.initCell Width.w32) n108) (.app1 (Fn1.initCell Width.w32) n109)⟩]
def tailR : List SymGlobalRead := [⟨n10, n62, Width.w32⟩, ⟨n10, n73, Width.w32⟩, ⟨n10, n104, Width.w32⟩, ⟨n10, n105, Width.w32⟩, ⟨n10, n83, Width.w32⟩, ⟨n10, n84, Width.w32⟩, ⟨n10, n108, Width.w32⟩, ⟨n10, n109, Width.w32⟩]
def exitW : List SymGlobalWrite := []
def exitR : List SymGlobalRead := []
def exitB : List SymStvBase := []
def exitG : List SymTerm := []

end Sol.F32O.N
