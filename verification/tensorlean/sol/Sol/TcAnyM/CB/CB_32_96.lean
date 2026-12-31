import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_32_96 : cpaCellOKr 32 63 96 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
