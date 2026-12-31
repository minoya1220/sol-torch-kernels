import Sol.TcK192.GemmPosG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc
namespace Sol.TcK192.GemmPosG
open Sol.Tc
def LL : Nat := 2698
#eval ((List.range LL).filter fun k => kdAt k = .bar)
#eval ((List.range LL).filter fun k => kdAt k = .commit)
#eval ((List.range LL).filterMap fun k => match kdAt k with | .wait m => some (k, m) | _ => none)
#eval ((List.range LL).filter fun k => kdAt k = .cpa)
#eval ((List.range LL).filter fun k => kdAt k = .stsh)
#eval ((List.range LL).filter fun k => kdAt k = .stvsh)
end Sol.TcK192.GemmPosG
