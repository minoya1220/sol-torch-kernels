import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_16_4 : srcCellOK 16 134 32 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
