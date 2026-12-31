import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_128_112 : cpaCellOKr 128 13 112 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
