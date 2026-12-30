import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_4_96 : cpaCellOKr 4 682 96 32 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
