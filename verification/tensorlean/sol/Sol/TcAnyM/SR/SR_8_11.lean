import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_8_11 : srcCellOK 8 290 88 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
