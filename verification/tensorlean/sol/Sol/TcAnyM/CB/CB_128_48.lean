import Sol.TcAnyM.CellT

namespace Sol.TcAnyM.ThreadM

set_option maxRecDepth 100000 in
theorem cb_128_48 : cpaCellOKr 128 13 48 16 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
