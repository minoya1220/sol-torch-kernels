import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_64_64 : cpaCellOKr 64 29 64 32 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
