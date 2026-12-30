import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_2_15 : srcCellOK 2 1000 120 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
