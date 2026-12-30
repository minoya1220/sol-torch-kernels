import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_4_16 : cpaCellOKr 4 682 16 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
