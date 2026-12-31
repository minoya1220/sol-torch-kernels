import re,sys,os
k=int(sys.argv[1]); S=int(sys.argv[2]); R=int(sys.argv[3])   # S full stretches, last has R steps
d=f'/root/ext/tlA/sol/Sol/TcK{k}'; pre=f'Sol.TcK{k}'
L=200*S+R
p=f'{d}/GemmLitG.lean'; s=open(p).read()
s=s.replace('#lit cksG : List CSt := ckFrom 17 cs0',f'#lit cksG : List CSt := ckFrom {S+1} cs0')
s=s.replace('decAllG 76 (ck 16)).getD cs0',f'decAllG {R} (ck {S})).getD cs0')
s=s.replace('(List.range 17).map fun j => tabFrom (if j = 16 then 76 else 200) (ck j)',f'(List.range {S+1}).map fun j => tabFrom (if j = {S} then {R} else 200) (ck j)')
open(p,'w').write(s)
# stretch modules
for j in range(0,17):
    q=f'{d}/GemmTrG{j:02d}.lean'
    if os.path.exists(q): os.remove(q)
for j in range(S):
    open(f'{d}/GemmTrG{j:02d}.lean','w').write(f'''import {pre}.GemmLitG

/-! Kernel-checked stretch {j} of the GEMM's trace: steps {200*j} to {200*j+200}. -/

namespace {pre}.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_{j:02d} : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck {j}) (ck {j+1}) (tab {j}) = true := by
  decide +kernel

end {pre}.GemmRunG
''')
open(f'{d}/GemmTrG{S:02d}.lean','w').write(f'''import {pre}.GemmLitG

/-! Kernel-checked last stretch of the GEMM's trace: steps {200*S} to {L}, to a state with nothing left to run. -/

namespace {pre}.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_{S:02d} : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo {R} (ck {S}) cEndLG (tab {S}) = true ∧
    cEndLG.fr = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end {pre}.GemmRunG
''')
p=f'{d}/GemmTraceG.lean'; s=open(p).read()
s=re.sub(r'^import .*GemmTrG\d\d\n','',s,flags=re.M)
s=''.join(f'import {pre}.GemmTrG{j:02d}\n' for j in range(S+1))+s
s=s.replace('stretch_16',f'stretch_{S:02d}').replace('h76','hR')
cases=''.join(f'  · exact stretch_{j:02d}\n' for j in range(S))
s=re.sub(r'(  interval_cases j\n)(  · exact stretch_\d\d\n)+', lambda m: m.group(1)+cases, s)
s=s.replace('theorem stretchTab : ∀ j, j < 16 →',f'theorem stretchTab : ∀ j, j < {S} →')
s=s.replace('j ≤ 16 → cstepN',f'j ≤ {S} → cstepN')
s=s.replace('3276',str(L)).replace('200 * 16 + 76',f'200 * {S} + {R}').replace('reach_ck 16 le_rfl',f'reach_ck {S} le_rfl')
s=s.replace('k / 200 ≤ 16',f'k / 200 ≤ {S}').replace('k / 200 = 16',f'k / 200 = {S}').replace('then 76 else 200',f'then {R} else 200').replace('h16','hS')
open(p,'w').write(s)
print('ok',L)
