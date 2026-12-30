import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_8_32 : cpaCellOKr 8 290 32 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
