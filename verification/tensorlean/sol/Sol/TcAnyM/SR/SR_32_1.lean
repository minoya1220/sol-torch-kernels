import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_32_1 : srcCellOK 32 63 8 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
