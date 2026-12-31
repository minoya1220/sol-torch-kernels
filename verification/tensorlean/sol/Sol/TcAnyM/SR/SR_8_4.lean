import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_8_4 : srcCellOK 8 290 32 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
