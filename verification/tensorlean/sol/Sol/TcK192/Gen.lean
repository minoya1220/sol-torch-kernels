import Sol.TcK192.GemmAddrG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc PtxSem.Symbolic.Reconstruct.TermEquiv
namespace Sol.TcK192.GemmAddrG
open Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG Sol.TcK192.GemmInvG
def LLg : Nat := endPos
def NCg : Nat := cpaPos.length
def BBg : Nat := if NCg ≤ 32 then 32 else 64
def PBg : Nat := barsL.length - 2
def keyAtg (k : Nat) : Nat × Nat := ((tabAt k).1.1 - 1, (tabAt k).1.2)
def ldAddrg (k t : Nat) : Nat := match ldmL.lookup (keyAtg k) with
  | some A => ((evalTidOnly t A).getD 0).toNat | none => 0
def ldCondg (k o i t : Nat) : Bool :=
  let q := cpaPos.getD i 0
  let p := ph k
  decide (o < 128) && decide (i < NCg) && dstN o q == ldAddrg k t &&
  decide (1 ≤ p) && decide (p ≤ PBg) && decide (q < barsL.getD (p - 1) 0) &&
  decide (cm q < lw (barsL.getD (p - 1) 0 + 1)) &&
  cpaPos.all fun q' => !(keyOf q' == keyOf q && decide (q < q') && decide (q' ≤ barsL.getD p 0))
def ldmPosg : List Nat := (List.range LLg).filter fun k => kdAt k == .ldm
def mmaPosg : List Nat := (List.range LLg).filter fun k => kdAt k == .mma
def candsg : Std.HashMap Nat (List (Nat × Nat)) :=
  (List.range 128).foldl (fun m o => (List.range NCg).foldl (fun m i =>
    let d := dstN o (cpaPos.getD i 0); m.insert d ((o, i) :: (m.getD d []))) m) {}
def rowg (k : Nat) : List Nat := (List.range 128).map fun t =>
  match (candsg.getD (ldAddrg k t) []).find? (fun (o, i) => ldCondg k o i t) with
  | some (o, i) => BBg * o + i | none => 999999
def outg : String :=
  let rows := ldmPosg.map rowg
  let bad := rows.any (·.contains 999999)
  s!"-- bad={bad} nldm={ldmPosg.length} nmma={mmaPosg.length} NC={NCg} BB={BBg} PB={PBg}\n" ++
  s!"def ldmPosL : List Nat := {ldmPosg}\n" ++
  String.join ((List.range rows.length).map fun j => s!"def ldRow{j} : List Nat := {rows.getD j []}\n") ++
  s!"def ldTab : List (List Nat) := [{", ".intercalate ((List.range rows.length).map fun j => s!"ldRow{j}")}]\n" ++
  s!"def mmaPosL : List Nat := {mmaPosg}\n"
#eval IO.FS.writeFile "/tmp/gk/tab192.txt" outg
end Sol.TcK192.GemmAddrG
