import Sol.TcAnyM.SrcT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem sr_4_2 : srcCellOK 4 682 16 8 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
