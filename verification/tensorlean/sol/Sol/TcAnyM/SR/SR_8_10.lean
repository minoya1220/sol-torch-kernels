import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_8_10 : srcCellOK 8 290 80 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
