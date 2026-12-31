import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_2_112 : cpaCellOKr 2 1000 112 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
