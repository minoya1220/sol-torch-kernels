import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_64_1 : srcCellOK 64 29 8 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
