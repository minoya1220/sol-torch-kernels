import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_128_0 : srcCellOK 128 13 0 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
