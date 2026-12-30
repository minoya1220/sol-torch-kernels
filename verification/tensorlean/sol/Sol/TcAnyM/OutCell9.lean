import Sol.TcAnyM.OutCellT

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyM

set_option maxRecDepth 100000 in
theorem cell9 : cellB stw9 = true := by decide +kernel

end Sol.TcAnyM.ThreadM
