import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_16_16 : cpaCellOKr 16 134 16 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
