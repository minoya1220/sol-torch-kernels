import re,sys,os
k=int(sys.argv[1]); S=int(sys.argv[2]); R=int(sys.argv[3])
d=f'/root/ext/tlA/sol/Sol/TcK{k}'; pre=f'Sol.TcK{k}'
L=200*S+R
p=f'{d}/GemmLitE.lean'; s=open(p).read()
s=s.replace('#lit cksE : List CSt := ckFrom 16 cs0',f'#lit cksE : List CSt := ckFrom {S+1} cs0')
s=s.replace('decAllE 199 (ck 15)).getD cs0',f'decAllE {R} (ck {S})).getD cs0')
s=s.replace('(List.range 16).map fun j => tabFrom (if j = 15 then 199 else 200) (ck j)',f'(List.range {S+1}).map fun j => tabFrom (if j = {S} then {R} else 200) (ck j)')
open(p,'w').write(s)
for j in range(0,16):
    q=f'{d}/GemmTrE{j:02d}.lean'
    if os.path.exists(q): os.remove(q)
for j in range(S):
    open(f'{d}/GemmTrE{j:02d}.lean','w').write(f'''import {pre}.GemmLitE

/-! Kernel-checked stretch {j} of the GEMM's trace on a launch with partial edge tiles: steps
{200*j} to {200*j+200}. -/

namespace {pre}.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_{j:02d} : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck {j}) (ck {j+1}) (tab {j}) = true := by
  decide +kernel

end {pre}.GemmRunE
''')
open(f'{d}/GemmTrE{S:02d}.lean','w').write(f'''import {pre}.GemmLitE

/-! Kernel-checked last stretch of the GEMM's trace on a launch with partial edge tiles: steps
{200*S} to {L}, to the first of the epilogue's stores, where lanes take different branches. -/

namespace {pre}.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_{S:02d} : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo {R} (ck {S}) cEndLE (tab {S}) = true ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEndLE = none := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end {pre}.GemmRunE
''')
p=f'{d}/GemmTraceE.lean'; s=open(p).read()
s=re.sub(r'^import .*GemmTrE\d\d\n','',s,flags=re.M)
s=''.join(f'import {pre}.GemmTrE{j:02d}\n' for j in range(S+1))+s
s=s.replace('stretch_15',f'stretch_{S:02d}')
cases=''.join(f'  · exact stretch_{j:02d}\n' for j in range(S))
s=re.sub(r'(  interval_cases j\n)(  · exact stretch_\d\d\n)+', lambda m: m.group(1)+cases, s)
s=s.replace('theorem stretchTab : ∀ j, j < 15 →',f'theorem stretchTab : ∀ j, j < {S} →')
s=s.replace('j ≤ 15 → cstepN',f'j ≤ {S} → cstepN')
s=s.replace('abbrev kE : Nat := 3199',f'abbrev kE : Nat := {L}').replace('k < 3199 := hk',f'k < {L} := hk')
s=s.replace('200 * 15 + 199',f'200 * {S} + {R}').replace('reach_ck 15 le_rfl',f'reach_ck {S} le_rfl')
s=s.replace('k / 200 ≤ 15',f'k / 200 ≤ {S}').replace('k / 200 = 15',f'k / 200 = {S}').replace('then 199 else 200',f'then {R} else 200').replace('h15','hS')
open(p,'w').write(s)
print('ok',L)
