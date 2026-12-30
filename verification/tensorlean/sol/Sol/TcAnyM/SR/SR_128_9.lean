import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_128_9 : srcCellOK 128 13 72 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
