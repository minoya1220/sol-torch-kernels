import Sol.TcK512.GemmLitE
import Sol.Tc.GemmStretch

-- steps 3000 to 3200 of the edge tiles' shared trace
namespace Sol.TcK512.E
open Sol.Tc Sol.Tc.GemmRunE

trace_stretch decAllE (ck 16) 15 200

end Sol.TcK512.E
