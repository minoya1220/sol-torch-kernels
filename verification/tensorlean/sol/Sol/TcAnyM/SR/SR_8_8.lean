import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_8_8 : srcCellOK 8 290 64 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
