import Sol.V1Paths
import Sol.V1Body
open PtxSem.Semantics PtxSem.Symbolic
namespace Sol.V1Test
open Sol.V1
def u : SymTerm → SymTerm → SymTerm := fun x y =>
  .app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := false, sat := false, approx := false, full := false } (FTy.f32)) x y
theorem ok : PathsOk Sol.V1Body.add u := ⟨by decide, by decide, by decide, by decide⟩
end Sol.V1Test
