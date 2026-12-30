import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_16_0 : cpaCellOKr 16 134 0 32 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
