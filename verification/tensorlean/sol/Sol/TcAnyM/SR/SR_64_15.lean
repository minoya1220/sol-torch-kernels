import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_64_15 : srcCellOK 64 29 120 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
