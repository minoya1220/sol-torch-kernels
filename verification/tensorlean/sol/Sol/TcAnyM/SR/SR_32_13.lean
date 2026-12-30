import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_32_13 : srcCellOK 32 63 104 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
