import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_2_32 : cpaCellOKr 2 1000 32 32 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
