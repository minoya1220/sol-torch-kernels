import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_8_64 : cpaCellOKr 8 290 64 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
