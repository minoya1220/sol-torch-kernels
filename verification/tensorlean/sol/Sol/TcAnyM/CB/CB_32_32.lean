import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_32_32 : cpaCellOKr 32 63 32 32 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
