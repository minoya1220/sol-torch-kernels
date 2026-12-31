import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_64_112 : cpaCellOKr 64 29 112 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
